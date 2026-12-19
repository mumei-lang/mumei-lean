atom bounded_increment(x: i64) -> i64
    requires: x >= 0 && x <= 99;
    ensures: x + 1 <= 100;
    body: { x + 1 };
