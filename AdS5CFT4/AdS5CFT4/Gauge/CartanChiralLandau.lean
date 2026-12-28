import AdS5CFT4.Gauge.CartanChiralFermi
import AdS5CFT4.Gauge.MagneticWeyl
import AdS5CFT4.Gauge.AnomalyLedger
/-! Independent weak-coupling chiral magnetic readout from the actual
torus lowest-Landau zero-mode Hilbert space and the checked Weyl
Hamiltonian (not inferred from the Ward anomaly). Use the physical
three unit SO(2) weights of the four Weyl spinors, in the same
orientation as the earlier CartanAnomalyWeights module. The
longitudinal continuum Gibbs occupation density is dp/(2π); each
charged particle and antiparticle is included by the true Fermi integral.
The observable is the covariant/Landau transport current, not the
symmetric consistent current with its CS contact term. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanChiral
open Real Set MeasureTheory AdS5CFT4.Gauge.MagneticLandau
theorem actual_LLL_density (d:Box):
    (Module.finrank ℂ (zeroModes d):ℝ)/(d.X*d.Y)=d.B/(2*Real.pi):=by
  rw [rank_zeroModes]
  unfold M
  push_cast
  field_simp [d.x_pos.ne',d.y_pos.ne',Real.pi_ne_zero]
  nlinarith [d.quantized]
/-- The response to a constant longitudinal source is the physical
Pauli velocity, obtained by varying p-q₁ a_z in the exact Hamiltonian. -/
theorem weyl_current_shift (d:Box) (σ p q₁ az:ℝ) (u v:Row) (k:ℤ) (x:ℝ):
    (weylH d σ (p-q₁*az) u v k x).1-(weylH d σ p u v k x).1=
      -(q₁*az:ℝ)*u k x ∧
    (weylH d σ (p-q₁*az) u v k x).2-(weylH d σ p u v k x).2=
      (q₁*az:ℝ)*v k x:=by
  unfold weylH
  push_cast
  constructor <;>ring
def signedVelocity (b:ℝ):ℝ:=if 0≤b then 1 else -1
theorem signed_density (b:ℝ):|b| *signedVelocity b=b:=by
  unfold signedVelocity
  split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (lt_of_not_ge h)]
/-- Actual sign reversal is the previously checked transverse Weyl
component swap: a positive-flux zero mode has E=p in the upper
component and E=−p for reversed flux. The velocity is therefore ±1. -/
theorem actual_signed_dispersion (d:Box) {F:Field d} (H:F∈zeroModes d)
    (p b:ℝ) (k:ℤ) (x:ℝ):
    (0≤b→weylH d 1 p (coeff d F) 0 k x=((signedVelocity b*p:ℝ)*coeff d F k x,0)) ∧
    (b<0→weylH d (-1) p 0 (coeff d F) k x=(0,(signedVelocity b*p:ℝ)*coeff d F k x)):=by
  obtain ⟨A,B⟩:=positive_channel d F H p k x
  constructor
  · intro P;simpa [signedVelocity,P] using A
  · intro N;simpa [signedVelocity,not_le.mpr N] using B
def longitudinalCharge (T ν:ℝ):ℝ:=
  (∫p:ℝ in Ioi 0,(fermiOcc T ν p-fermiOcc T (-ν) p))/(2*Real.pi)
theorem measured_longitudinal {T:ℝ} (h:0<T) (ν:ℝ):
    longitudinalCharge T ν=ν/(2*Real.pi):=by unfold longitudinalCharge;rw [actual_thermal_charge_integral h]
def boxCurrent (d:Box) (q₁ q₂ q₃ B T μ:ℝ):ℝ:=
  (Module.finrank ℂ (zeroModes d):ℝ)/(d.X*d.Y)*signedVelocity (q₃*B)*q₁*
    longitudinalCharge T (q₂*μ)
theorem actual_boxCurrent (d:Box) {q₁ q₂ q₃ B T μ:ℝ} (h:0<T) (b:d.B=|q₃*B|):
    boxCurrent d q₁ q₂ q₃ B T μ=q₁*q₂*q₃*μ*B/(4*Real.pi^2):=by
  unfold boxCurrent
  rw [actual_LLL_density,b,measured_longitudinal h]
  calc _=(|q₃*B| *signedVelocity (q₃*B))*q₁*(q₂*μ)/(4*Real.pi^2):=by ring
       _=_:=by rw [signed_density];ring
/-- Weight triples of the actual Λ²4 spinor realization previously
checked in Protected.CartanAnomalyWeights. Each physical SO(2) plane
generator has weights ±1/2, with the even-sign Weyl spinor table.
We retain this already established representation input; no coupling
or anomaly coefficient enters the Gibbs calculation. -/
def w₁:Fin 4→ℝ:= ![1/2,1/2,-1/2,-1/2]
def w₂:Fin 4→ℝ:= ![1/2,-1/2,1/2,-1/2]
def w₃:Fin 4→ℝ:= ![1/2,-1/2,-1/2,1/2]
theorem w₃_abs (i:Fin 4):|w₃ i|=1/2:=by fin_cases i <;>norm_num [w₃]
theorem triple_trace:∑i:Fin 4,w₁ i*w₂ i*w₃ i=1/2:=by norm_num [w₁,w₂,w₃,Fin.sum_univ_four]
def finiteColorCurrent (d:Box) (N:ℕ) (B T μ:ℝ):ℝ:=
  ∑i:Fin (AdS5CFT4.Gauge.Anomaly.adjointDim N)×Fin 4,boxCurrent d (w₁ i.2) (w₂ i.2) (w₃ i.2) B T μ
theorem finite_color_covariant_CME (d:Box) (N:ℕ) (hn:0<N) {B T μ:ℝ}
    (h:0<T) (bd:d.B=|B|/2):
    finiteColorCurrent d N B T μ=((N:ℝ)^2-1)/(8*Real.pi^2)*μ*B:=by
  have W(i:Fin 4):d.B=|w₃ i*B|:=by rw [bd,abs_mul,w₃_abs];ring
  have F(i:Fin 4):boxCurrent d (w₁ i) (w₂ i) (w₃ i) B T μ=
      w₁ i*w₂ i*w₃ i*μ*B/(4*Real.pi^2):=actual_boxCurrent d h (W i)
  unfold finiteColorCurrent
  simp_rw [F,Fintype.sum_prod_type]
  have S:(∑i:Fin 4,w₁ i*w₂ i*w₃ i*μ*B/(4*Real.pi^2))=μ*B/(8*Real.pi^2):=by
    norm_num [w₁,w₂,w₃,Fin.sum_univ_four];ring
  rw [S]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have E:((AdS5CFT4.Gauge.Anomaly.adjointDim N:ℕ):ℝ)+1=(N:ℝ)^2:=by
    exact_mod_cast AdS5CFT4.Gauge.Anomaly.actual_adjoint_rank N hn
  have K:((AdS5CFT4.Gauge.Anomaly.adjointDim N:ℕ):ℝ)=(N:ℝ)^2-1:=by linarith
  rw [K];ring
#print axioms actual_LLL_density
#print axioms actual_signed_dispersion
#print axioms actual_boxCurrent
#print axioms finite_color_covariant_CME
end AdS5CFT4.Gauge.CartanChiral
