import AdS5CFT4.SUSY.EdgeChargeSpin
import AdS5CFT4.SUSY.AllChargeGravityRows

/-! # Bivariate scalar-primary projection with every descendant subtracted
Multiply the log-U tree divided by U² by x−y, where U=xy and
1−V=x+y−xy.  In the long superblock convention its two chiral factors
are x^i F_{i+3}(x), y^k F_{k+3}(y) after stripping (xy)³.  Thus a
primary of twist 4+2n, spin l lies at (i,k)=(n+l+1,n), with its
antisymmetric image also present. The lower-triangular recursion acts
in each variable, rather than mistaking a Mellin shell coefficient
for a primary. At any fixed bidegree the algorithm is finite. -/
open Finset
namespace AdS5CFT4.SUSY.BlockJet

/-- Exact chiral Gauss series coefficient, with integer positive h. -/
def gauss (h:ℕ):ℕ→ℚ
| 0=>1
| m+1=>(h+m:ℚ)^2/((m+1:ℚ)*(2*h+m))*gauss h m

theorem actual_gauss (h m:ℕ):(gauss h m:ℝ)=PositiveBlock.coeff h m:=by
  induction m with
  | zero=>simp [gauss,PositiveBlock.coeff]
  | succ m ih=>simp only [gauss,PositiveBlock.coeff,PositiveBlock.step, Rat.cast_mul,Rat.cast_div,Rat.cast_pow,
    Rat.cast_add,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat,ih]

def solve (f:ℕ→ℚ)(n:ℕ):ℚ:=
  f n-∑i:Fin n,gauss ((i:ℕ)+3) (n-i)*solve f i
termination_by n
decreasing_by exact i.isLt

def assemble (a:ℕ→ℚ)(n:ℕ):=a n+∑i:Fin n,gauss ((i:ℕ)+3) (n-i)*a i

theorem unmix (f:ℕ→ℚ)(n:ℕ):assemble (solve f) n=f n:=by
  unfold assemble;nth_rw 1 [solve];ring

theorem unique (a:ℕ→ℚ)(n:ℕ):solve (assemble a) n=a n:=by
  induction n using Nat.strong_induction_on with
  | ind n ih=>
    rw [solve]
    change (a n+∑i:Fin n,gauss ((i:ℕ)+3) (n-i)*a i)-
      (∑i:Fin n,gauss ((i:ℕ)+3) (n-i)*solve (assemble a) i)=a n
    have K:(∑i:Fin n,gauss ((i:ℕ)+3) (n-i)*solve (assemble a) i)=
        ∑i:Fin n,gauss ((i:ℕ)+3) (n-i)*a i:=by
      apply sum_congr rfl;intro i _;rw [ih i i.isLt]
    rw [K];ring

/-- At bidegree (a,b), send the raw polynomial into chiral-primary data. -/
def extract (raw:ℕ→ℕ→ℚ)(a b:ℕ):=solve (fun i↦solve (raw i) b) a

theorem reconstruct (raw:ℕ→ℕ→ℚ)(a b:ℕ):
    assemble (fun k↦assemble (fun i↦extract raw i k) a) b=raw a b:=by
  simp only [extract,unmix]

/-- Genuine change from U,V to x,y. Each Taylor monomial of the original
Euler integral contributes only the displayed finite bivariate terms. -/
theorem binomial {R:Type*}[CommRing R](x y:R)(m:ℕ):
    (x+y-x*y)^m=∑ b∈range (m+1),∑ i∈range (b+1),
      ((m.choose b:R)*(b.choose i:R)*(-1)^i)*x^(m-b+i)*y^b:=by
  rw [show x+y-x*y=((-x+1)*y)+x by ring,add_pow]
  apply sum_congr rfl;intro b hb
  rw [mul_pow,add_pow]
  simp only [one_pow,mul_one,neg_eq_neg_one_mul x,mul_pow]
  simp only [mul_sum,sum_mul]
  apply sum_congr rfl;intro i hi
  rw [pow_add];ring

end AdS5CFT4.SUSY.BlockJet
