import AdS5CFT4.SUSY.FreeCurrentRows
import AdS5CFT4.Protected.StressTensorNormalization

/-! # The full positive even-spin twist-two sector of a genuine free OPE
For the Wick-normal-ordered quadratic in one real adjoint scalar,
the inverse-colour four-point polynomial follows by the measured finite
colour sum. Here its complete twist-two component U+U/V is resolved
into actual 4d DO blocks (not just coefficients at a collinear limit).
The two cross-ratios can be any distinct Euclidean reals in (0,1). -/
open Finset Filter Real
noncomputable section
namespace AdS5CFT4.SUSY.FreeCurrents
open PositiveBlock
def k (l:ℕ)(z:ℝ):=z^(l+1)*series ((l:ℝ)+1) z
def rat (z:ℝ):=z+z/(1-z)
def terms (z:ℝ)(n i:ℕ):=z^n*band n i

theorem column (i:ℕ){z:ℝ}(p:0≤z)(d:z<1):
    HasSum (fun n↦terms z n i) (weight (2*i)*z^(2*i)*series (((2*i:ℕ):ℝ)+1) z):=by
  have H:=(real_sum (h:=((2*i:ℕ):ℝ)+1) (by positivity) p d).mul_left (weight (2*i)*z^(2*i))
  have E:∑j∈range (2*i),terms z j i=0:=by
    apply sum_eq_zero;intro j hj;rw [mem_range] at hj;simp [terms,band,not_le_of_gt hj]
  rw [←hasSum_nat_add_iff' (2*i),E,sub_zero];apply H.congr_fun
  intro j;unfold terms band;rw [if_pos (by omega),Nat.add_sub_cancel_right,←entry,pow_add];ring

theorem finite_row (z:ℝ)(n:ℕ):HasSum (terms z n) (z^n*(if n=0 then 2 else 1)):=by
  rw [←row n,mul_sum];apply hasSum_sum_of_ne_finset_zero
  intro i h;rw [mem_range] at h;simp [terms,band,show ¬2*i≤n by omega]

theorem total {z:ℝ}(p:0≤z)(d:z<1):
    HasSum (fun n:ℕ↦z^n*(if n=0 then 2 else 1)) (1+1/(1-z)):=by
  rw [←hasSum_nat_add_iff' 1,sum_range_one]
  have H:=(hasSum_geometric_of_lt_one p d).mul_left z
  have K:1+1/(1-z)-z^0*(if (0:ℕ)=0 then 2 else 1)=z*(1-z)⁻¹:=by
    simp;field_simp [(sub_pos.mpr d).ne'];ring
  rw [K];apply H.congr_fun;intro i;simp [pow_succ];ring

theorem tower {z:ℝ}(p:0≤z)(d:z<1):
    HasSum (fun i:ℕ↦weight (2*i)*k (2*i) z) (rat z):=by
  have P (i j:ℕ):0≤terms z i j:=by
    unfold terms band;split_ifs <;>first | apply mul_nonneg (pow_nonneg p _) (mul_nonneg (by positivity) (Bpos _ _).le) | simp
  have J:Summable (Function.uncurry (terms z)):=by
    apply (summable_prod_of_nonneg (fun v↦P v.1 v.2)).mpr
    refine ⟨fun n↦(finite_row z n).summable,?_⟩
    simp only [(finite_row z _).tsum_eq];exact (total p d).summable
  have E:=J.tsum_comm
  simp only [(finite_row z _).tsum_eq,(column _ p d).tsum_eq,(total p d).tsum_eq] at E
  have K:=(summable_prod_of_nonneg (f:=fun v:ℕ×ℕ↦terms z v.2 v.1) (fun v↦P v.2 v.1)).mp J.prod_symm
  have S:=(E ▸ (K.2.congr (fun i↦(column i p d).tsum_eq)).hasSum).mul_left z
  rw [show z*(1+1/(1-z))=rat z by unfold rat;ring] at S
  apply S.congr_fun;intro i;unfold k;rw [pow_succ];ring

def current (l:ℕ)(z b:ℝ):=z*b/(z-b)*(k l z-k l b)
def sector (z b:ℝ):=z*b+z*b/((1-z)*(1-b))
theorem full {z b:ℝ}(p:0<z)(q:z<1)(u:0<b)(v:b<1)(e:z≠b):
    HasSum (fun i:ℕ↦weight (2*i)*current (2*i) z b) (sector z b):=by
  have T:=((tower p.le q).sub (tower u.le v)).mul_left (z*b/(z-b))
  have E:z*b/(z-b)*(rat z-rat b)=sector z b:=by unfold rat sector;field_simp [sub_ne_zero.mpr e,(sub_pos.mpr q).ne',(sub_pos.mpr v).ne'] <;>ring
  rw [E] at T;apply T.congr_fun;intro i;unfold current;ring

theorem raw {d:ℕ}(D:0<d)(g:ℕ→ℝ)(h:g 1*g 11≠0)(z b:ℝ)
    (X:g 2*g 7/(g 1*g 11)=z*b)(Y:g 3*g 6/(g 1*g 11)=z*b/((1-z)*(1-b))):
    AdS5CFT4.Protected.StressWick.rawFour d g/((2*(d:ℝ))^2*(g 1*g 11)^2)=
      1+(z*b)^2+(z*b/((1-z)*(1-b)))^2+4/d*(sector z b+(z*b)*(z*b/((1-z)*(1-b)))):=by
  rw [AdS5CFT4.Protected.StressWick.reduced_free D g h,X,Y];rfl

#print axioms full
#print axioms raw
end AdS5CFT4.SUSY.FreeCurrents
