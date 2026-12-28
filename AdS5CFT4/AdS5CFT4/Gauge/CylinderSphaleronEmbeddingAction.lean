import AdS5CFT4.Gauge.CylinderSphaleronEmbedding
/-! Same physical right-invariant cylinder curvature, now with
the actual d-dimensional irreducible finite colour matrices. The
whole selected action scales with the independently measured
Dynkin trace index, no large-d approximation. -/
noncomputable section
namespace AdS5CFT4.Gauge.CylinderSphaleron.Embedding
open Matrix Complex Real
open scoped Matrix

def gaugeField(d:ℕ)(R f:ℝ)(i:Fin 3):M d:=((-f/R:ℝ):ℂ) • J d i
def magField(d:ℕ)(R f:ℝ)(i:Fin 3):M d:=
    ((2/R:ℝ):ℂ) • gaugeField d R f i+
    (-Complex.I) • AdS5CFT4.Localization.RankJumpNahm.comm (gaugeField d R f (cyc1 i)) (gaugeField d R f (cyc2 i))
theorem mag_read(d:ℕ)(R f:ℝ)(i:Fin 3):
    magField d R f i=((2*f*(f-1)/R^2:ℝ):ℂ) • J d i:=by
  unfold magField gaugeField AdS5CFT4.Localization.RankJumpNahm.comm
  rw [smul_mul_smul,smul_mul_smul,←smul_sub]
  change _+(-Complex.I) • ((((-f/R:ℝ):ℂ)*((-f/R:ℝ):ℂ)) •
       AdS5CFT4.Localization.RankJumpNahm.comm (J d (cyc1 i)) (J d (cyc2 i)))=_
  rw [comm_cycle]
  simp only [smul_smul,←add_smul]
  apply congrArg (fun c:ℂ=>c • J d i)
  push_cast
  ring_nf <;>simp [Complex.I_sq] <;>ring
def trSq {d:ℕ}(A:M d):ℂ:=(A*A).trace
theorem square_read(d:ℕ)(c:ℝ)(i:Fin 3):
    trSq ((c:ℂ) • J d i)=((2*index d*c^2:ℝ):ℂ):=by
  unfold trSq
  rw [smul_mul_smul,Matrix.trace_smul,trace_square]
  push_cast
  change _*_=_
  ring
theorem electric_measure(d:ℕ)(R v:ℝ):
    (∑i:Fin 3,trSq (gaugeField d R v i)).re= index d*(6*v^2/R^2):=by
  unfold gaugeField
  simp_rw [square_read]
  rw [←Complex.ofReal_sum,Complex.ofReal_re]
  simp only [Fin.sum_univ_three]
  ring
theorem magnetic_measure(d:ℕ)(R f:ℝ):
    (∑i:Fin 3,trSq (magField d R f i)).re=index d*(24*f^2*(f-1)^2/R^4):=by
  simp_rw [mag_read,square_read]
  rw [←Complex.ofReal_sum,Complex.ofReal_re]
  simp only [Fin.sum_univ_three]
  ring
def embeddedEnergy(d:ℕ)(R g f v:ℝ):ℝ:=
    (2/g^2)*spatialVolume R*((∑i:Fin 3,trSq (gaugeField d R v i)).re+
         (∑i:Fin 3,trSq (magField d R f i)).re)/2
theorem embedded_energy(d:ℕ)(R g f v:ℝ)(hr:R≠0):
    embeddedEnergy d R g f v=index d*energy R g f v:=by
  unfold embeddedEnergy energy
  rw [electric_measure,magnetic_measure,electric_sum,magnetic_sum R f hr]
  ring
theorem finite_barrier(d:ℕ)(R g:ℝ)(hr:R≠0)(hg:g≠0):
    embeddedEnergy d R g (1/2) 0=index d*3*π^2/(g^2*R):=by
  rw [embedded_energy d R g _ _ hr,(sphaleron_stationary hr hg).2]
  ring
#print axioms mag_read
#print axioms embedded_energy
#print axioms finite_barrier
end AdS5CFT4.Gauge.CylinderSphaleron.Embedding
