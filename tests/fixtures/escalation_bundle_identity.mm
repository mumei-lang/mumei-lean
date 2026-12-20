atom identity(x: i64) -> i64
requires: true;
ensures: result == x;
body: { x };

atom fermat_positive(x: i64, y: i64, z: i64) -> i64
requires: x > 0 && y > 0 && z > 0;
ensures: x * x * x + y * y * y != z * z * z;
body: { identity(x) };

atom fermat_negative(x: i64, y: i64, z: i64) -> i64
requires: x < 0 && y < 0 && z < 0;
ensures: x * x * x + y * y * y != z * z * z;
body: { identity(z) };
