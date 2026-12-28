import AdS5CFT4.Moduli.D3MagneticPairRRDilaton
/-! Linearized massless IIB exchange of two parallel D3
sources with one magnetic plane each. The propagator weights
are the standard ten-dimensional harmonic-gauge graviton
trace reversal 1/8, scalar and spatial NS components 2,
and electric RR form components −2 in units κ10² T3² G6.
They are explicit field theory propagator inputs. All local
source strengths were obtained from the genuine DBI/WZ action.
Reference: Lu, Ning, Wei, Xu arXiv:0902.1716v3, eqs. 35–39,
71–84 (D_{p−2},D_p branch), not the full string annulus. -/
noncomputable section
namespace AdS5CFT4.Moduli.MagneticPair
open Real Matrix Finset
open scoped BigOperators

abbrev I10:=Fin 4⊕Fin 6
def sign10:I10→ℝ:=Sum.elim (fun i=>if i=0 then -1 else 1) (fun _=>1)
def stress10(f:ℝ):I10→ℝ:=Sum.elim (stress 1 f) (fun _=>0)
def stressTensor(f:ℝ):Matrix I10 I10 ℝ:=diagonal (stress10 f)
def stressTrace(f:ℝ):ℝ:=∑i:I10,sign10 i*stressTensor f i i
def stressPair(f g:ℝ):ℝ:=∑i:I10,∑j:I10,sign10 i*sign10 j*stressTensor f i j*stressTensor g i j

theorem actual_stress_trace(f:ℝ):stressTrace f= -2*(massFactor f+1/massFactor f):=by
  norm_num [stressTrace,stressTensor,stress10,sign10,stress,Fintype.sum_sum_type,Fin.sum_univ_four]
  ring

theorem actual_stress_pair(f g:ℝ):
    stressPair f g=2*massFactor f*massFactor g+2/(massFactor f*massFactor g):=by
  unfold stressPair stressTensor
  have H(i j:I10):sign10 i*sign10 j*diagonal (stress10 f) i j*diagonal (stress10 g) i j=
      if i=j then stress10 f i*stress10 g i else 0:=by
    by_cases h:i=j
    · subst j
      cases i with
      | inl μ => simp [sign10];split <;>ring
      | inr I => simp [sign10]
    · simp [Matrix.diagonal_apply,h]
  simp only [H,sum_ite_eq',mem_univ,if_true]
  norm_num [stress10,stress,Fintype.sum_sum_type,Fin.sum_univ_four]
  ring

/-- Dimensionless attraction coefficient, after factoring out
the positive common κ²T3² static Green kernel. -/
def exchangeCoeff(f g:ℝ):ℝ:=
    stressPair f g-stressTrace f*stressTrace g/8+
      2*dilatonSource 1 f*dilatonSource 1 g+
      2*nsSource 1 f*nsSource 1 g-2-2*f*g

theorem actual_exchange_square(f g:ℝ):
    exchangeCoeff f g=(massFactor f*massFactor g-(1+f*g))^2/(massFactor f*massFactor g):=by
  have Hf:f^2=massFactor f^2-1:=by rw [factor_sq];ring
  have Hg:g^2=massFactor g^2-1:=by rw [factor_sq];ring
  unfold exchangeCoeff dilatonSource nsSource
  rw [actual_stress_pair,actual_stress_trace,actual_stress_trace]
  rw [show (massFactor f*massFactor g-(1+f*g))^2=
    massFactor f^2*massFactor g^2+1+2*f*g+f^2*g^2-
      2*massFactor f*massFactor g*(1+f*g) by ring,Hf,Hg]
  field_simp [(factor_pos f).ne',(factor_pos g).ne']
  <;>ring

theorem angle_square_identity(f g:ℝ):
    (massFactor f*massFactor g)^2-(1+f*g)^2=(f-g)^2:=by
  rw [mul_pow,factor_sq,factor_sq]
  ring

theorem no_force_iff(f g:ℝ):exchangeCoeff f g=0 ↔ f=g:=by
  rw [actual_exchange_square]
  constructor
  · intro H
    have Z:(massFactor f*massFactor g-(1+f*g))^2=0:=
      (div_eq_zero_iff.mp H).resolve_right (mul_ne_zero (factor_pos f).ne' (factor_pos g).ne')
    have V:massFactor f*massFactor g=1+f*g:=
      sub_eq_zero.mp (sq_eq_zero_iff.mp Z)
    have I:=angle_square_identity f g
    rw [V,sub_self] at I
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp I.symm)
  · intro H;subst g
    rw [←pow_two,factor_sq]
    ring

theorem attraction_nonnegative(f g:ℝ):0≤exchangeCoeff f g:=by
  rw [actual_exchange_square]
  exact div_nonneg (sq_nonneg _) (mul_nonneg (factor_pos f).le (factor_pos g).le)

theorem magnetic_attraction {f g:ℝ}(h:f≠g):0 < exchangeCoeff f g:=
  lt_of_le_of_ne (attraction_nonnegative f g) (Ne.symm (fun E=>h ((no_force_iff f g).mp E)))

#print axioms actual_stress_trace
#print axioms actual_stress_pair
#print axioms actual_exchange_square
#print axioms no_force_iff
#print axioms magnetic_attraction
end AdS5CFT4.Moduli.MagneticPair
