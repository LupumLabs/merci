use super::*;
use proptest::prelude::*;

const LIMITS: JsonLimits = JsonLimits {
    depth: 32,
    nodes: 10_000,
};

fn row(value: u32) -> Entry<u32> {
    Entry {
        group: "Lean.Petri".to_owned(),
        value,
    }
}

#[test]
fn disjoint_metadata_changes_merge_and_semantic_conflicts_are_located() {
    let b = serde_json::json!({"proof":{"theorem":"old","artifact":"old"}});
    let t = serde_json::json!({"proof":{"theorem":"new","artifact":"old"}});
    let s = serde_json::json!({"proof":{"theorem":"old","artifact":"new"}});
    assert_eq!(
        merge_json(Some(&b), Some(&t), Some(&s), LIMITS, &|_| false),
        Ok(Some(
            serde_json::json!({"proof":{"theorem":"new","artifact":"new"}})
        ))
    );
    let conflict = serde_json::json!({"proof":{"theorem":"other","artifact":"new"}});
    assert_eq!(
        merge_json(Some(&b), Some(&t), Some(&conflict), LIMITS, &|_| false),
        Err(Error::Conflict(vec!["proof".into(), "theorem".into()]))
    );
}

#[test]
fn derived_fields_require_an_explicit_policy() {
    let b = serde_json::json!({"hash":"base"});
    let t = serde_json::json!({"hash":"target"});
    let s = serde_json::json!({"hash":"source"});
    assert!(merge_json(Some(&b), Some(&t), Some(&s), LIMITS, &|_| false).is_err());
    assert_eq!(
        merge_json(Some(&b), Some(&t), Some(&s), LIMITS, &|p| p == ["hash"]),
        Ok(Some(t.clone()))
    );
}

#[test]
fn identity_arrays_preserve_target_order_and_append_source_additions() {
    let b = serde_json::json!([{"id":"b","body":0},{"id":"a","body":0}]);
    let t = serde_json::json!([{"id":"b","body":1},{"id":"a","body":0},{"id":"c","body":3}]);
    let s = serde_json::json!([{"id":"b","body":0},{"id":"a","body":2},{"id":"d","body":4}]);
    assert_eq!(
        merge_json(Some(&b), Some(&t), Some(&s), LIMITS, &|_| false),
        Ok(Some(
            serde_json::json!([{"id":"b","body":1},{"id":"a","body":2},{"id":"c","body":3},{"id":"d","body":4}])
        ))
    );
    let duplicate = serde_json::json!([{"id":"a"},{"id":"a"}]);
    assert!(matches!(
        merge_json(None, None, Some(&duplicate), LIMITS, &|_| false),
        Err(Error::DuplicateId(_, _))
    ));
    assert!(
        merge_json(
            Some(&b),
            Some(&t),
            Some(&serde_json::json!([])),
            LIMITS,
            &|_| false
        )
        .is_err()
    );
}

#[test]
fn nested_duplicate_ids_are_refused_before_copying_any_input() {
    let invalid = serde_json::json!({"modules":[{"id":"Petri","claims":[{"id":"a"},{"id":"a"}]}]});
    let valid = serde_json::json!({"modules":[]});
    let error = Error::DuplicateId(
        vec!["modules".into(), "Petri".into(), "claims".into()],
        "a".into(),
    );
    for inputs in [
        [None, None, Some(&invalid)],
        [Some(&invalid), Some(&invalid), Some(&invalid)],
        [Some(&invalid), Some(&valid), Some(&valid)],
        [Some(&valid), Some(&invalid), Some(&valid)],
    ] {
        assert_eq!(
            merge_json(inputs[0], inputs[1], inputs[2], LIMITS, &|_| false),
            Err(error.clone())
        );
    }
}

#[test]
fn explicit_relocations_cannot_hide_behind_equal_positional_rows() {
    let base = vec![row(0), row(1)];
    let target = vec![row(0), row(1), row(2)];
    let mappings = [Relocation {
        source_position: 0,
        target_position: 2,
        source_entry: row(0),
        target_entry: row(2),
    }];
    assert!(matches!(
        plan_replay(&base, &target, &base, &mappings, 100),
        Err(Error::HistoryOrder(1))
    ));
}

#[test]
fn ordered_arrays_are_atomic_and_unchanged_inputs_still_consume_budget() {
    let b = serde_json::json!([0]);
    let t = serde_json::json!([0, 1]);
    let s = serde_json::json!([0, 2]);
    assert!(merge_json(Some(&b), Some(&t), Some(&s), LIMITS, &|_| false).is_err());
    let value = serde_json::json!({"nested":[1]});
    assert_eq!(
        merge_json(
            Some(&value),
            Some(&value),
            Some(&value),
            JsonLimits {
                depth: 32,
                nodes: 1
            },
            &|_| false
        ),
        Err(Error::Nodes)
    );
    assert_eq!(
        merge_json(
            None,
            None,
            Some(&value),
            JsonLimits {
                depth: 1,
                nodes: 100
            },
            &|_| false
        ),
        Err(Error::Depth)
    );
}

#[test]
fn successive_replay_requires_exact_injective_ordered_relocations() {
    let base = vec![row(0), row(1), row(2)];
    let target = vec![row(0), row(9), row(11), row(12)];
    let source = vec![row(0), row(1), row(2), row(3)];
    let mut mappings = vec![
        Relocation {
            source_position: 1,
            target_position: 2,
            source_entry: row(1),
            target_entry: row(11),
        },
        Relocation {
            source_position: 2,
            target_position: 3,
            source_entry: row(2),
            target_entry: row(12),
        },
    ];
    let plan = plan_replay(&base, &target, &source, &mappings, 100).unwrap();
    assert_eq!(plan.target(), target);
    assert_eq!(plan.additions(), &[row(3)]);
    assert_eq!(
        plan.positions().map(|(a, b, _)| (a, b)).collect::<Vec<_>>(),
        vec![(3, 4)]
    );
    assert!(matches!(
        plan_replay(&base, &target, &source, &[], 100),
        Err(Error::MissingBase(1))
    ));
    mappings[0].target_entry = row(99);
    assert!(matches!(
        plan_replay(&base, &target, &source, &mappings, 100),
        Err(Error::Relocation(1))
    ));
    mappings[0].target_entry = row(12);
    mappings[0].target_position = 3;
    assert!(matches!(
        plan_replay(&base, &target, &source, &mappings, 100),
        Err(Error::HistoryOrder(2))
    ));
    mappings[1].target_entry = row(11);
    mappings[1].target_position = 2;
    assert!(matches!(
        plan_replay(&base, &target, &source, &mappings, 100),
        Err(Error::HistoryOrder(2))
    ));
}

#[test]
fn receipts_cannot_drop_duplicate_events_or_change_their_group() {
    let base = vec![row(1), row(1)];
    let target = vec![row(2)];
    let mut mappings = vec![
        Relocation {
            source_position: 0,
            target_position: 0,
            source_entry: row(1),
            target_entry: row(2),
        },
        Relocation {
            source_position: 1,
            target_position: 0,
            source_entry: row(1),
            target_entry: row(2),
        },
    ];
    assert!(matches!(
        plan_replay(&base, &target, &base, &mappings, 100),
        Err(Error::HistoryOrder(1))
    ));
    mappings[0].target_entry.group = "Other.Proof".into();
    assert!(matches!(
        plan_replay(&base, &target, &base, &mappings, 100),
        Err(Error::Relocation(0))
    ));
    mappings[0].target_entry = row(2);
    mappings[1].source_position = 0;
    assert!(matches!(
        plan_replay(&base, &target, &base, &mappings, 100),
        Err(Error::Relocation(0))
    ));
}

#[test]
fn rewritten_source_and_over_budget_inputs_are_refused() {
    let base = vec![row(1)];
    let source = vec![row(2)];
    assert!(matches!(
        plan_replay(&base, &base, &source, &[], 100),
        Err(Error::SourceHistory(0))
    ));
    assert!(matches!(
        plan_replay(&base, &base, &base, &[], 2),
        Err(Error::Rows)
    ));
}

fn json_values() -> impl Strategy<Value = Value> {
    prop_oneof![
        Just(Value::Null),
        any::<bool>().prop_map(Value::from),
        any::<i32>().prop_map(Value::from),
    ]
    .prop_recursive(6, 128, 8, |inner| {
        prop_oneof![
            prop::collection::vec(inner.clone(), 0..4).prop_map(Value::Array),
            prop::collection::btree_map("[a-z]{1,3}", inner, 0..4)
                .prop_map(|fields| Value::Object(fields.into_iter().collect())),
        ]
    })
}

fn dimensions(value: &Value) -> (usize, usize) {
    let children: Vec<_> = match value {
        Value::Array(values) => values.iter().map(dimensions).collect(),
        Value::Object(fields) => fields.values().map(dimensions).collect(),
        _ => Vec::new(),
    };
    let nodes = 1 + children.iter().map(|(nodes, _)| nodes).sum::<usize>();
    let depth = children
        .iter()
        .map(|(_, depth)| depth + 1)
        .max()
        .unwrap_or(0);
    (nodes, depth)
}

proptest! {
    #[test]
    fn json_ceilings_match_tree_dimensions(value in json_values()) {
        let (nodes, depth) = dimensions(&value);
        let limits = JsonLimits { depth, nodes };
        prop_assert_eq!(merge_json(None, None, Some(&value), limits, &|_| false), Ok(Some(value.clone())));
        prop_assert_eq!(merge_json(Some(&value), Some(&value), Some(&value), JsonLimits { depth, nodes: 3 * nodes }, &|_| false), Ok(Some(value.clone())));
        prop_assert_eq!(merge_json(Some(&value), Some(&value), Some(&value), JsonLimits { depth, nodes: 3 * nodes - 1 }, &|_| false), Err(Error::Nodes));
        prop_assert_eq!(merge_json(None, None, Some(&value), JsonLimits { depth, nodes: nodes - 1 }, &|_| false), Err(Error::Nodes));
        if depth > 0 {
            prop_assert_eq!(merge_json(None, None, Some(&value), JsonLimits { depth: depth - 1, nodes }, &|_| false), Err(Error::Depth));
        }
    }

    #[test]
    fn equal_records_still_obey_every_explicit_receipt_position(
        positions in prop::collection::vec(0usize..12, 0..12),
    ) {
        let base = vec![row(0); positions.len()];
        let target = vec![row(0); 12];
        let mappings = positions.iter().enumerate().map(|(source_position, &target_position)| Relocation {
            source_position, target_position, source_entry: row(0), target_entry: row(0),
        }).collect::<Vec<_>>();
        let ordered = positions.windows(2).all(|pair| pair[0] < pair[1]);
        prop_assert_eq!(plan_replay(&base, &target, &base, &mappings, 100).is_ok(), ordered);
    }

    #[test]
    fn replay_preserves_every_target_event_and_every_source_suffix(
        prefix in prop::collection::vec(any::<u32>(), 0..20),
        target_tail in prop::collection::vec(any::<u32>(), 0..20),
        source_tail in prop::collection::vec(any::<u32>(), 0..20),
    ) {
        let base=prefix.into_iter().map(row).collect::<Vec<_>>();
        let target=base.iter().cloned().chain(target_tail.into_iter().map(row)).collect::<Vec<_>>();
        let source=base.iter().cloned().chain(source_tail.into_iter().map(row)).collect::<Vec<_>>();
        let plan=plan_replay(&base,&target,&source,&[],1000).unwrap();
        prop_assert_eq!(plan.target(),target.as_slice());
        prop_assert_eq!(plan.additions(),&source[base.len()..]);
        prop_assert_eq!(plan.positions().map(|(_,n,_)| n).collect::<Vec<_>>(),(target.len()..target.len()+source.len()-base.len()).collect::<Vec<_>>());
    }
}

#[test]
fn source_only_edits_keep_target_order_inside_objects() {
    let base = serde_json::json!({"nested":{"items":[{"id":"a"},{"id":"b"}]}});
    let source = serde_json::json!({"nested":{"items":[{"id":"b"},{"id":"c"},{"id":"a"}]}});
    let expected = serde_json::json!({"nested":{"items":[{"id":"a"},{"id":"b"},{"id":"c"}]}});
    assert_eq!(
        merge_json(Some(&base), Some(&base), Some(&source), LIMITS, &|_| false).unwrap(),
        Some(expected)
    );
}
