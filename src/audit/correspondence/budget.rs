pub const fn add_bounded(total: &mut usize, amount: usize, limit: usize) -> bool {
    match total.checked_add(amount) {
        Some(next) if next <= limit => {
            *total = next;
            true
        }
        _ => false,
    }
}

#[cfg(kani)]
#[kani::proof]
fn budget_is_total_and_transactional() {
    let total: usize = kani::any();
    let amount: usize = kani::any();
    let limit: usize = kani::any();
    let mut observed = total;
    let accepted = add_bounded(&mut observed, amount, limit);
    let sum = total as u128 + amount as u128;
    assert_eq!(accepted, sum <= limit as u128);
    if accepted {
        assert_eq!(observed as u128, sum);
    } else {
        assert_eq!(observed, total);
    }
}
