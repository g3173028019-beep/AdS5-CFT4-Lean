import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum
/-! Actual finite regular complex polygons, including their common
half-step rotation. No continuum angular distribution: exactly n
equally charged source positions. -/
noncomputable section
open Complex Finset
open scoped ComplexConjugate BigOperators
namespace AdS5CFT4.Moduli.Polygon
def ω(n:ℕ):ℂ:=Complex.exp (2*Real.pi*Complex.I/n)
def halfPhase(n:ℕ):ℂ:=ω (2*n)
lemma root_primitive(n:ℕ)(hn:0<n):IsPrimitiveRoot (ω n) n:=
 Complex.isPrimitiveRoot_exp n (by omega)
lemma root_norm(n:ℕ)(hn:0<n):‖ω n‖=1:=(root_primitive n hn).norm'_eq_one (by omega)
lemma root_unit(n:ℕ)(hn:0<n):ω n*conj (ω n)=1:=by
 rw [Complex.mul_conj',root_norm n hn];norm_num
lemma half_unit(n:ℕ)(hn:0<n):halfPhase n*conj (halfPhase n)=1:=root_unit _ (by omega)
lemma half_pow(n:ℕ)(hn:0<n):(halfPhase n)^n= -1:=by
 have H:=root_primitive (2*n) (by omega)
 have E:((halfPhase n)^n)^2=1:=by
  rw [←pow_mul,mul_comm n 2];exact H.pow_eq_one
 have N:(halfPhase n)^n≠1:=H.pow_ne_one_of_pos_of_lt (by omega) (by omega)
 have P:((halfPhase n)^n-1)*((halfPhase n)^n+1)=0:=by linear_combination E
 have A:((halfPhase n)^n+1)=0:=(mul_eq_zero.mp P).resolve_left (sub_ne_zero.mpr N)
 exact eq_neg_of_add_eq_zero_left A
lemma finite_geometric_zero(n:ℕ)(a:ℂ)(ha:a^n=1)(hne:a≠1):
 (∑j:Fin n,a^j.val)=0:=by
 have E:(∑j:Fin n,a^j.val)=∑j∈range n,a^j:=by
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl;intro j hj
  rw [dif_pos (Finset.mem_range.mp hj)]
 rw [E]
 have H:=geom_sum_mul a n
 rw [ha,sub_self] at H
 exact (mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr hne)
lemma root_pair_filter(n:ℕ)(hn:0<n)(r s:ℕ)(hr:r<n)(hs:s<n):
 (∑j:Fin n,(ω n^j.val)^r*(conj (ω n^j.val))^s)=if r=s then (n:ℂ) else 0:=by
 let a:=ω n^r*(conj (ω n))^s
 have unit:=root_unit n hn
 have H:=root_primitive n hn
 have E(j:Fin n):(ω n^j.val)^r*(conj (ω n^j.val))^s=a^j.val:=by
  unfold a
  simp only [map_pow,mul_pow,←pow_mul]
  rw [Nat.mul_comm j.val r,Nat.mul_comm j.val s]
 simp only [E]
 by_cases h:r=s
 · subst s
   have h1:a=1:=by unfold a;rw [←mul_pow,unit,one_pow]
   simp [h1]
 · rw [if_neg h]
   have h1:a^n=1:=by
    unfold a
    rw [mul_pow,←pow_mul,Nat.mul_comm r n,pow_mul,H.pow_eq_one,one_pow,
        ←pow_mul,Nat.mul_comm s n,pow_mul,←map_pow,H.pow_eq_one,map_one,one_pow,one_mul]
   have hn1:a≠1:=by
    intro he
    have G:a*ω n^s=ω n^r:=by
     unfold a
     rw [mul_assoc,mul_comm ((conj (ω n))^s),←mul_pow,unit,one_pow,mul_one]
    rw [he,one_mul] at G
    exact h (H.pow_inj hr hs G.symm)
   exact finite_geometric_zero n a h1 hn1
def point(n:ℕ)(ρ:ℝ)(u:ℂ)(j:Fin n):ℂ:=(ρ:ℂ)*u*ω n^j.val
theorem finite_mixed_moment(n:ℕ)(hn:0<n)(ρ:ℝ)(u:ℂ)(hu:u*conj u=1)
 (r s:ℕ)(hr:r<n)(hs:s<n):
 (∑j:Fin n,(point n ρ u j)^r*(conj (point n ρ u j))^s)=
   if r=s then (n:ℂ)*(ρ:ℂ)^(r+s) else 0:=by
 have E(j:Fin n):(point n ρ u j)^r*(conj (point n ρ u j))^s=
   (ρ:ℂ)^(r+s)*(u^r*(conj u)^s)*((ω n^j.val)^r*(conj (ω n^j.val))^s):=by
  unfold point
  simp only [map_mul,Complex.conj_ofReal,mul_pow,pow_add]
  ring
 simp only [E,←Finset.mul_sum,root_pair_filter n hn r s hr hs]
 by_cases h:r=s
 · subst s
   rw [if_pos rfl,if_pos rfl,←mul_pow,hu,one_pow,mul_one]
   ring
 · rw [if_neg h,if_neg h,mul_zero]
lemma top_holomorphic_moment(n:ℕ)(hn:0<n)(ρ:ℝ)(u:ℂ):
 (∑j:Fin n,(point n ρ u j)^n)=(n:ℂ)*(ρ:ℂ)^n*u^n:=by
 have E(j:Fin n):(point n ρ u j)^n=(ρ:ℂ)^n*u^n:=by
  unfold point
  rw [mul_pow,mul_pow,←pow_mul,Nat.mul_comm j.val n,pow_mul,(root_primitive n hn).pow_eq_one,one_pow,mul_one]
 simp [E];ring
#print axioms finite_mixed_moment
#print axioms top_holomorphic_moment
#print axioms half_pow
end AdS5CFT4.Moduli.Polygon
