import AdS5CFT4.SUSY.ChargeBlockJet

/-! # Exact finite arithmetic for the charge-mixed primary matrix
Analytic coefficients have finite integer Gamma arguments. We retain
the signed, separately normalized rational coefficients of both trees;
their common right-contour sign is included. A corner coefficient
never involves an infinite tail of either U or 1−V. -/
open Finset
namespace AdS5CFT4.SUSY.BlockJet

abbrev Qfac (n:ℕ):ℚ:=n.factorial
def residue (r j:ℕ):ℚ:=(-1:ℚ)^(j+1)*(-1:ℚ)^(j-r)/(Qfac j*Qfac (j-r))
def nSG (r:ℕ):ℚ:=4*(r+2:ℚ)/Qfac r
def nR (r:ℕ):ℚ:=(r+2:ℚ)*(r+3)*(r+4)*(r+5)/Qfac r
def sCoef (r j m:ℕ):ℚ:=residue r j*nSG r/(8*(j+1:ℚ))*Qfac (j+3)*Qfac (j+1)*
  ((m+(j+3)).choose (j+3):ℚ)*Qfac (j+m+2)*Qfac (j+2)/Qfac (2*j+m+5)
def cCoef (r j m:ℕ):ℚ:=residue r j*nR r*Qfac (j+3)^4/Qfac (2*j+7)*gauss (j+4) m

/-- The x^a y^b coefficient of (1−V)^m from the true binomial
expansion: each nonzero term in x^((m−b)+i)y^b is evaluated once. -/
def mark (m a b:ℕ):ℚ:=
  if b≤ m ∧ m-b≤a ∧ a≤ m then
    (m.choose b:ℚ)*(b.choose (a-(m-b)):ℚ)*(-1:ℚ)^(a-(m-b)) else 0

theorem mark_thin (m a b:ℕ)(h:a+b< m):mark m a b=0:=by
  unfold mark;rw [if_neg (by omega)]

theorem tagged (m a b:ℕ):
    (∑k∈range (m+1),∑i∈range (k+1),
      if k=b ∧ m-k+i=a then (m.choose k:ℚ)*(k.choose i:ℚ)*(-1:ℚ)^i else 0)=mark m a b:=by
  classical
  by_cases H:b≤ m ∧ m-b≤a ∧ a≤ m
  · rw [mark,if_pos H]
    rw [sum_eq_single b]
    · rw [sum_eq_single (a-(m-b))]
      · rw [if_pos (by omega)]
      · intro i hi J;rw [if_neg (by omega)]
      · intro J;exact False.elim (J (mem_range.mpr (by omega)))
    · intro k hk K;apply sum_eq_zero;intro i hi;rw [if_neg (by omega)]
    · intro B;exact False.elim (B (mem_range.mpr (by omega)))
  · rw [mark,if_neg H];apply sum_eq_zero;intro k hk;apply sum_eq_zero;intro i hi
    rw [mem_range] at hk hi;rw [if_neg (by omega)]

def coefUV (f:ℕ→ℕ→ℕ→ℚ)(r a b:ℕ):ℚ:=
  ∑j∈range (min a b+1), if r≤j then
    ∑m∈range (a+b-2*j+1),f r j m*mark m (a-j) (b-j) else 0

def rawJet (f:ℕ→ℕ→ℕ→ℚ)(r a b:ℕ):ℚ:=
  (if a=0 then 0 else coefUV f r (a-1) b)-
  (if b=0 then 0 else coefUV f r a (b-1))

def primary (f:ℕ→ℕ→ℕ→ℚ)(r n l:ℕ):=extract (rawJet f r) (n+l+1) n

theorem genuine (f:ℕ→ℕ→ℕ→ℚ)(r a b:ℕ):
    assemble (fun k↦assemble (fun i↦extract (rawJet f r) i k) a) b=rawJet f r a b:=
  reconstruct .. 

#print axioms tagged
#print axioms genuine
end AdS5CFT4.SUSY.BlockJet
