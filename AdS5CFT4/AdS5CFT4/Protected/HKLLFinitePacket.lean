import AdS5CFT4.Protected.HKLLHardWallFlux
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Genuine finite positive-frequency linear superposition on
a shared finite radial hard wall. Its KG sesquilinear current is
expanded before any orthogonality is invoked. -/
noncomputable section
namespace AdS5CFT4.Protected.HKLL
open Real Complex Finset MeasureTheory
open scoped BigOperators Classical ComplexConjugate
variable {ι:Type*}[Fintype ι]

def packet(d:ℝ)(a:ι→FourierMode)(c:ι→ℂ)(z t:ℝ):ℂ:=
  ∑i,c i*timeMode d (a i) z t
def packetPrime(d:ℝ)(a:ι→FourierMode)(c:ι→ℂ)(z t:ℝ):ℂ:=
  ∑i,-Complex.I*((a i).omega:ℂ)*(c i*timeMode d (a i) z t)
lemma packet_jet(d:ℝ)(a:ι→FourierMode)(c:ι→ℂ)(z t:ℝ):
    HasDerivAt (packet d a c z) (packetPrime d a c z t) t:=by
  have H:=HasDerivAt.sum (u:=univ) (fun i _=>(time_mode_jet d (a i) z t).const_mul (c i))
  convert H using 1
  · ext y;simp [packet,Finset.sum_apply]
  · unfold packetPrime
    apply sum_congr rfl
    intro i _
    ring
def coefficient(a:ι→FourierMode)(c:ι→ℂ)(i:ι)(t:ℝ):ℂ:=
  c i*boundaryPhase (-(a i).omega) t
def packetPair(a:ι→FourierMode)(c:ι→ℂ)(i j:ι)(t:ℝ):ℂ:=
  (((a i).omega+(a j).omega:ℝ):ℂ)*conj (coefficient a c i t)*coefficient a c j t
lemma component_read(d:ℝ)(hd:3<d)(a:ι→FourierMode)(c:ι→ℂ)(i:ι)(z t:ℝ):
    c i*timeMode d (a i) z t=coefficient a c i t*(realMode d (a i) z:ℂ):=by
  rw [timeMode,mode_is_real d hd,coefficient]
  ring
def packetCurrent(d:ℝ)(a:ι→FourierMode)(c:ι→ℂ)(z t:ℝ):ℂ:=
  Complex.I*(conj (packet d a c z t)*deriv (packet d a c z) t-
    conj (deriv (packet d a c z) t)*packet d a c z t)
theorem packet_actual_cross(d:ℝ)(hd:3<d)(a:ι→FourierMode)(c:ι→ℂ)(z t:ℝ):
    packetCurrent d a c z t=∑i,∑j,packetPair a c i j t*
      (realMode d (a i) z:ℂ)*(realMode d (a j) z:ℂ):=by
  rw [packetCurrent,(packet_jet d a c z t).deriv]
  unfold packet packetPrime
  simp only [map_sum]
  rw [sum_mul,sum_mul]
  simp_rw [mul_sum]
  rw [←sum_sub_distrib]
  simp_rw [←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [component_read d hd,component_read d hd]
  simp only [map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,neg_neg,packetPair]
  push_cast
  linear_combination (-((a i).omega:ℂ)-((a j).omega:ℂ))*(conj (coefficient a c i t))*
    (coefficient a c j t)*(realMode d (a i) z:ℂ)*(realMode d (a j) z:ℂ)*Complex.I_mul_I
def packetDensity(L d:ℝ)(a:ι→FourierMode)(c:ι→ℂ)(z t:ℝ):ℂ:=
  (AdS5CFT4.Protected.ScalarKL.sliceVolume L z*AdS5CFT4.Protected.ScalarKL.unitTimeNormal L z:ℝ)*packetCurrent d a c z t
lemma sliceFactor(L z:ℝ)(hL:0<L)(hz:0<z):
    AdS5CFT4.Protected.ScalarKL.sliceVolume L z*AdS5CFT4.Protected.ScalarKL.unitTimeNormal L z=L^3*z⁻¹^3:=by
  rw [AdS5CFT4.Protected.ScalarKL.volume_read,AdS5CFT4.Protected.ScalarKL.unitTimeNormal]
  field_simp [hL.ne',hz.ne'] <;> ring
theorem packet_density_expand(L d:ℝ)(hL:0<L)(hd:3<d)(a:ι→FourierMode)(c:ι→ℂ)(z t:ℝ)(hz:0<z):
    packetDensity L d a c z t=∑i,∑j,(L:ℂ)^3*packetPair a c i j t*
      (pairWeight d (a i) (a j) z:ℂ):=by
  rw [packetDensity,sliceFactor L z hL hz,packet_actual_cross d hd]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold pairWeight
  push_cast;ring
lemma coefficient_abs(a:ι→FourierMode)(c:ι→ℂ)(i:ι)(t:ℝ):
    ‖coefficient a c i t‖=‖c i‖:=by
  rw [coefficient,boundaryPhase,norm_mul,Complex.norm_exp]
  have E:(Complex.I*((-(a i).omega:ℝ):ℂ)*(t:ℂ)).re=0:=by simp [Complex.mul_re]
  rw [E,Real.exp_zero,mul_one]
lemma diagonal_pair(a:ι→FourierMode)(c:ι→ℂ)(i:ι)(t:ℝ):
    packetPair a c i i t=(2*(a i).omega*‖c i‖^2:ℝ):=by
  unfold packetPair
  have H:conj (coefficient a c i t)*coefficient a c i t=(‖c i‖^2:ℝ):=by
    rw [mul_comm,Complex.mul_conj',←Complex.ofReal_pow,coefficient_abs]
  rw [mul_assoc,H]
  push_cast;ring
#print axioms packet_jet
#print axioms packet_actual_cross
#print axioms packet_density_expand
#print axioms diagonal_pair
end AdS5CFT4.Protected.HKLL
