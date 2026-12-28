import AdS5CFT4.SUSY.LightconePhysicalModes
import AdS5CFT4.SUSY.RadialAngularProjection
/-! Literal positive chiral powers are the actual analytically continued
round S³ Gegenbauer polynomial, not an independent assumed factorization.
For a,b>0 use z=e^((log a−log b)/2), w=z⁻¹ and E=Δ+n.
The original finite harmonic word times (ab)^(E/2) has exactly the
mode exponents used in the measured physical twist-accumulation proof. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveLightcone
open Real Set Filter Finset PositiveCrossing
open AdS5CFT4.Protected.GlobalCylinder
open scoped Topology Classical

def angularRoot(a b:ℝ):ℝ:=exp ((log a-log b)/2)

def etaChart(a b:ℝ):ℝ:=(angularRoot a b+angularRoot b a)/2

lemma angular_root_pair(a b:ℝ):angularRoot a b*angularRoot b a=1:=by
  unfold angularRoot
  rw [←exp_add,show (log a-log b)/2+(log b-log a)/2=0 by ring,exp_zero]

lemma actual_chiral_power(a b E:ℝ)(A:0<a)(B:0<b)(j k:ℕ)(K:k≤j):
    (a*b)^(E/2)*angularRoot a b^(j-k)*angularRoot b a^k=
      a^((E+(j:ℝ)-2*(k:ℝ))/2)*b^((E-(j:ℝ)+2*(k:ℝ))/2):=by
  unfold angularRoot
  rw [rpow_def_of_pos (mul_pos A B),log_mul A.ne' B.ne',←exp_nat_mul,←exp_nat_mul,
    ←exp_add,←exp_add,rpow_def_of_pos A,rpow_def_of_pos B,←exp_add]
  congr 1
  push_cast [Nat.cast_sub K]
  ring

theorem actual_chiral_word(a b E:ℝ)(A:0<a)(B:0<b)(j:ℕ):
    (a*b)^(E/2)*gegenOne j (etaChart a b)=
      ∑k∈range (j+1),a^((E+(j:ℝ)-2*(k:ℝ))/2)*b^((E-(j:ℝ)+2*(k:ℝ))/2):=by
  have H:angularRoot a b+angularRoot b a=2*etaChart a b:=by unfold etaChart;ring
  rw [←true_word H (angular_root_pair a b) j]
  unfold angularWord
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have K:k≤j:=by have:=mem_range.mp hk;omega
  rw [←mul_assoc,actual_chiral_power a b E A B j k K]

theorem actual_primary_angular_cell(d:PrimaryDatum)(x y:ℝ)(X:x∈UnitOpen)(Y:y∈UnitOpen)(n j:ℕ):
    (∑' k:ℕ,lcCell (primaryMode d) x y (n,j,k))=
    d.amplitude*d.B n j/(j+1:ℝ)*((rho x*rho y)^((d.dim+(n:ℝ))/2)*gegenOne j (etaChart (rho x) (rho y))):=by
  have A:=radial_pos X.1 X.2
  have B:=radial_pos Y.1 Y.2
  rw [actual_chiral_word (rho x) (rho y) (d.dim+n) A B j,Finset.mul_sum]
  rw [tsum_eq_sum (s:=range (j+1))]
  · apply Finset.sum_congr rfl
    intro k hk
    have K:k≤j:=by have:=mem_range.mp hk;omega
    simp only [lcCell,primaryMode,if_pos K]
    ring
  · intro k hk
    have K:¬k≤j:=by intro E;apply hk;exact mem_range.mpr (by omega)
    simp [lcCell,primaryMode,K]

#print axioms actual_chiral_power
#print axioms actual_chiral_word
#print axioms actual_primary_angular_cell
end AdS5CFT4.SUSY.PositiveLightcone
