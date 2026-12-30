import Valid
namespace StablePack

def unpack (width bits b : ℕ) : ℤ :=
  (((bits >>> (width*b)) % (1 <<< width) : ℕ) : ℤ) - ((1 <<< (width-1) : ℕ) : ℤ)

abbrev Upper := ℕ → ℕ × ℕ

def coeff (P : Upper) (x b : ℕ) : ℤ :=
  unpack (P x).1 (P x).2 (b-x-1)

def skew (P : Upper) (x b : ℕ) : ℤ :=
  if x<b then coeff P x b else if b<x then -coeff P b x else 0

def addStart (S : ℕ) (P : Upper) (x b : ℕ) : ℤ :=
  skew P x b + (if x=0 ∧ b=0 then (S:ℤ) else 0)

def simple (k S : ℕ) (P : Upper) (x : ℕ) : Bool :=
  valid (1 <<< 512) k S x (addStart S P x)

end StablePack
