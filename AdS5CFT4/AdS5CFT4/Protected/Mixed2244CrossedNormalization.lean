import AdS5CFT4.Protected.Mixed2244CrossedMeasure
import AdS5CFT4.Protected.Nonextremal334Dictionary

/-! Selected actual 2244 crossed tensor coefficient, in unit
two-point normalization. The null polarization choice has only
14,23,34 pair products nonzero, so its fixed-charge Wick contraction
has precisely two propagators on each of those three edges.
This is an unreduced R-tensor coefficient: the conventional
Ward ratio normalized by the vanishing 12 polarization is not used. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open AdS5CFT4.Protected.RoundFive
open scoped Classical
variable {N:ℕ}

def p1:Six:=![1,Complex.I,0,0,0,0]
def p2:Six:=![0,0,1/2,-Complex.I/2,0,0]
def p3:Six:=![0,0,1,Complex.I,1,Complex.I]
def p4:Six:=![1/2,-Complex.I/2,0,0,1/2,-Complex.I/2]

theorem actual_null_polarizations:scalar p1 p1=0∧scalar p2 p2=0∧scalar p3 p3=0∧scalar p4 p4=0:=by
 refine ⟨?_,?_,?_,?_⟩ <;>norm_num [scalar,p1,p2,p3,p4,Fin.sum_univ_succ] <;>ring_nf <;>simp [Complex.I_sq] <;>norm_num

theorem actual_crossed_polarizations:scalar p1 p2=0∧scalar p1 p3=0∧scalar p2 p4=0∧scalar p1 p4=1∧scalar p2 p3=1∧scalar p3 p4=1:=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>norm_num [scalar,p1,p2,p3,p4,Fin.sum_univ_succ] <;>ring_nf <;>simp [Complex.I_sq] <;>norm_num

def crossedUnit(F:P N):ℂ:=crossed2244 F/(Gaussian.inner (tTrace N 2) (tTrace N 2)*Gaussian.inner F F)

theorem crossed_unit_raw(hN:2≤N):crossedUnit (tTrace N 4)=
 4*(2*(N:ℂ)^2-3)^2/(((N:ℂ)^2-1)*((N:ℂ)^4-6*(N:ℂ)^2+18)):=by
 have H:0<N:=by omega
 have HR:(2:ℝ)≤N:=by exact_mod_cast hN
 have A:(N:ℝ)^2-1≠0:=by nlinarith
 have B:(N:ℝ)^4-6*(N:ℝ)^2+18≠0:=by nlinarith [sq_nonneg ((N:ℝ)^2-3)]
 have A':(N:ℂ)^2-1≠0:=by exact_mod_cast A
 have B':(N:ℂ)^4-6*(N:ℂ)^2+18≠0:=by exact_mod_cast B
 rw [crossedUnit,crossed_raw_four H,centered_norm2 H,su_norm4 H]
 field_simp [A',B',show (N:ℂ)≠0 by exact_mod_cast H.ne'] <;>ring

theorem crossed_unit_spo(hN:4≤N):crossedUnit (spo4 N)=0:=by
 rw [crossedUnit,crossed_particle_zero (by omega)];exact zero_div _

#print axioms actual_crossed_polarizations
#print axioms crossed_unit_raw
#print axioms crossed_unit_spo
end AdS5CFT4.Protected.OneBridge
