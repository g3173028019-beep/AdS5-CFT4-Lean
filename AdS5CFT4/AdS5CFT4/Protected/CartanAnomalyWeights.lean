import AdS5CFT4.Gauge.MagneticRWeights
import AdS5CFT4.Gauge.AnomalyLedger
/-! # Three independent R rotations and the consistent mixed SU(N) anomaly
The four Weyl charges are forced by the actual Λ²4 realization of the six
real scalars. Real parameters are the three physical unit SO(2) angular
rotations, *not* three copies of the equal-plane current. The external input is
the symmetric descent unit of one *left* Weyl fermion of charge q:
|δW|=1/(24π²) ∫ (q·λ)(q·F)∧(q·F), with a common boundary orientation
for all three terms and the Euclidean factor i suppressed. This is the
consistent anomaly, not its covariant threefold multiple. -/
noncomputable section
namespace AdS5CFT4.Protected.Cartan
open Matrix BigOperators Real AdS5CFT4.SUSY.Scalar
abbrev ThreeR:=Fin 3→ℝ
def weights (q:ThreeR):Fin 4→ℝ:=
  ![(q 0+q 1+q 2)/2,(q 0-q 1-q 2)/2,(-q 0+q 1-q 2)/2,(-q 0-q 1+q 2)/2]
def generator (q:ThreeR):FourByFour:=diagonal (fun i=>(weights q i:ℂ))
lemma trace_zero (q:ThreeR):∑ i,weights q i=0:=by simp [weights,Fin.sum_univ_four];ring
theorem unique_weights (a:Fin 4→ℝ) (q:ThreeR) (h:∑ i,a i=0) (e:∀ i:Fin 3,a 0+a i.succ=q i):
    a=weights q:=by
  have A:=e 0;have B:=e 1;have C:=e 2;simp only [Fin.sum_univ_four] at h
  change a 0+a 1=q 0 at A;change a 0+a 2=q 1 at B;change a 0+a 3=q 2 at C
  ext i;fin_cases i <;> simp [weights] <;> linarith
theorem acts_on_actual_six (q:ThreeR) (z:Three):
    Complex.I • (generator q*pack z+pack z*(generator q).transpose)=
      pack (fun j=>Complex.I*(q j:ℂ)*z j):=by
  ext i j;simp only [generator,diagonal_transpose,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,diagonal_mul,mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [weights,pack,map_mul] <;> push_cast <;> ring
/-- Six terms (all three labels different); identical-label cube, squared or
gravitational linear charge traces vanish, independently of the color count. -/
def mixed (a b c:ThreeR):ℝ:=
  a 0*b 1*c 2+a 0*b 2*c 1+a 1*b 0*c 2+a 1*b 2*c 0+a 2*b 0*c 1+a 2*b 1*c 0
theorem mixed_trace (a b c:ThreeR):∑ i,weights a i*weights b i*weights c i=mixed a b c/2:=by
  simp [weights,mixed,Fin.sum_univ_four];ring
def sourceAxis (k:Fin 3):ThreeR:=Pi.single k 1
theorem independent_plane (d:ℕ):
    2*(∑ i:Fin d×Fin 4,weights (sourceAxis 0) i.2*weights (sourceAxis 1) i.2*weights (sourceAxis 2) i.2)=d:=by
  rw [Fintype.sum_prod_type];simp only [mixed_trace,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num [mixed,sourceAxis,Pi.single_apply];ring
def weylUnit:ℝ:=1/(24*π^2)
def boundaryCoefficient (d:ℕ):ℝ:=
  weylUnit*2*(∑ i:Fin d×Fin 4,weights (sourceAxis 0) i.2*weights (sourceAxis 1) i.2*weights (sourceAxis 2) i.2)
theorem actual_color (N:ℕ) (h:0<N):
    boundaryCoefficient (AdS5CFT4.Gauge.Anomaly.adjointDim N)=((N:ℝ)^2-1)/(24*π^2):=by
  unfold boundaryCoefficient;rw [mul_assoc,independent_plane]
  have E:((AdS5CFT4.Gauge.Anomaly.adjointDim N:ℕ):ℝ)+1=(N:ℝ)^2:=by
    exact_mod_cast AdS5CFT4.Gauge.Anomaly.actual_adjoint_rank N h
  unfold weylUnit;field_simp [pi_ne_zero];linarith
end AdS5CFT4.Protected.Cartan
#print axioms AdS5CFT4.Protected.Cartan.acts_on_actual_six
#print axioms AdS5CFT4.Protected.Cartan.mixed_trace
#print axioms AdS5CFT4.Protected.Cartan.actual_color
