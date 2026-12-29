import Mathlib

namespace JointCode

def fac : ℕ → ℕ
  | 0 => 1
  | q+1 => fac q * (q+1)

def bin (q s : ℕ) : ℕ :=
  if q < s then 0 else fac q / (fac s * fac (q-s))

def total : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | q+1, f => total q f + f q

def every : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | q+1, f => (every q f && f q)

def unpack (width bits b : ℕ) : ℤ :=
  (((bits >>> (width*b)) % (1 <<< width) : ℕ) : ℤ) - ((1 <<< (width-1) : ℕ) : ℤ)

def weight (m h i : ℕ) (g : ℕ → ℤ) : ℤ :=
  total (i+1) fun j =>
    ((-1:ℤ)^j * (bin i j:ℤ) * (bin (h+i) j:ℤ)) *
      total (m-i+1) fun t => g (j+t) * (bin (m-i) t:ℤ)

def test (m y x : ℕ) (g : ℕ → ℤ) (T : ℕ) : Bool :=
  every (m+1) fun i =>
    if x=y ∧ i%2 ≠ x%2 then true
    else decide ((if x=m ∧ i=m then (T:ℤ) else 0) ≤ weight m (y-x) i g)

abbrev Payload := ℕ → ℕ → ℕ × ℕ

def line (P : Payload) (y x : ℕ) (b : ℕ) : ℤ :=
  if (P y x).1 = 0 then 0 else unpack (P y x).1 (P y x).2 b

def entry (n : ℕ) (P : Payload) (x y b : ℕ) : ℤ :=
  if x ≤ y ∧ x+y ≤ n ∧ y+b ≤ n then line P y x b else 0

def charge (n : ℕ) (T : ℕ → ℕ) (y : ℕ) : ℕ :=
  if n ≤ y+y then T y else 0

def origin (n k S : ℕ) (T : ℕ → ℕ) : ℤ :=
  (S:ℤ) * (bin n k : ℤ) - total (n+1) (fun y => (charge n T y:ℤ) * (bin n y:ℤ))

def baseline (n k S : ℕ) (T : ℕ → ℕ) (b : ℕ) : ℤ :=
  (if b=0 then origin n k S T else 0) - (if b=k then (S:ℤ) else 0) + 2 * (charge n T b:ℤ)

def excess (n k S : ℕ) (T : ℕ → ℕ) (P : Payload) (x y b : ℕ) : ℤ :=
  entry n P x y b - (if x=0 ∧ y=0 then baseline n k S T b else 0)

def orbit (G : ℕ → ℕ → ℕ → ℤ) (x y z : ℕ) : ℤ :=
  G x y z + G y x z + G y z x + G z y x + G z x y + G x z y

def lane (n k S : ℕ) (T : ℕ → ℕ) (P : Payload) (y : ℕ) : Bool :=
  (every (min y (n-y)+1) fun x => test (n-y) y x (line P y x) (charge n T y)) &&
  (every (min y (n-y)+1) fun b => every (b+1) fun x => decide (orbit (excess n k S T P) x b y = 0))

end JointCode

