import AdS5CFT4.Gauge.GlobalGravitonTensorBinding
import AdS5CFT4.Protected.KKSpinTwoAngular
/-! Selected external angular TT polarization of the true massive
IIB KK graviton in GLOBAL AdS5. The internal S⁵ harmonic mass is
measured independently by the earlier true angular Laplacian.
The linear KK external TT operator −∇²−2Riem+m² follows from
the previously checked ten-dimensional Einstein/RR product
equivalence (Gauge.IIBKKTensorGLMass, IIBKKTensorLichnerowicz).
Use original angular wave already checked; no full number of
massive spin-2 polarizations or full KK representation claimed. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalGraviton
open AdS5CFT4.Moduli.Black
open AdS5CFT4.Moduli.Black.Ix
open Real Finset
open scoped BigOperators
open AdS5CFT4.Moduli.GlobalKG (radialJet mode modeD modeDD omega actual_mode_first actual_mode_second physical_mode_radial)
namespace MassiveKK
open AdS5CFT4.Protected.KK.Angular

def mass(L:ℝ)(k:ℕ):ℝ:=(k:ℝ)*(k+4)/L^2
def Delta(k:ℕ):ℝ:=k+4
def frequency(k l n:ℕ):ℝ:=omega (Delta k) l n

/-- The internal geometry is genuinely S⁵, NOT the external S³.
Use the actual selected highest-weight real S⁵ harmonic sin^kθ cos(kφ)
and its true round unit angular Laplacian. -/
theorem measured_internal_mass {L θ:ℝ}(lp:0<L)(sp:0<sin θ)(cp:0<cos θ)(k:ℕ)(φ:ℝ):
    actualSphereLap 3 k θ φ/L^2= -mass L k*radialMode k θ*phaseMode k φ:=by
  rw [actual_laplacian 3 k θ φ sp cp]
  unfold mass
  field_simp [lp.ne'];ring

def residual(L u:ℝ)(k:ℕ)(J:Jets)(i j:Fin 3):ℝ:=
    tensorResidual L u J i j-mass L k*h u J.H J.T (.x i) (.x j)
theorem true_massive_angular_operator {L u:ℝ}(lp:0<L)(up:0<u)(k l:ℕ)(J:Jets)
    (tr:∑a:Fin 3,J.T a a=0)(symm:∀i j,J.T i j=J.T j i)
    (eig:∀i j,intrinsicRough J i j= -((l:ℝ)*(l+2)-2)*J.T i j)(i j:Fin 3):
    residual L u k J i j=u^2*(efScalarJet L u l J.H J.Hv J.Hr J.Hvr J.Hrr-
      mass L k*J.H)*J.T i j:=by
  rw [residual,actual_TT_tensor_wave lp up _ l tr symm eig]
  unfold h;ring

theorem true_massive_coordinate_transform {L u:ℝ}(lp:0<L)(up:0<u)(k l:ℕ)
    (H Ht Hx Htt Htx Hxx:ℝ):
    efScalarJet L u l H (Ht/L) (timeR L u*Ht+compactD L u*Hx)
      (timeR L u*Htt/L+compactD L u*Htx/L)
      ((timeR L u)^2*Htt+2*timeR L u*compactD L u*Htx+
        (compactD L u)^2*Hxx+timeRR L u*Ht+compactDD L u*Hx)-mass L k*H=
    (1-compact L u)/L^2*
      (4*compact L u*(1-compact L u)*Hxx+(8-4*compact L u)*Hx-Htt-
        (l:ℝ)*(l+2)/compact L u*H-Delta k*(Delta k-4)/(1-compact L u)*H):=by
  rw [actual_wave_transform lp up]
  have q:=compact_region lp up
  unfold mass Delta
  field_simp [lp.ne',(sub_pos.mpr q.2).ne'] <;>ring

/-- The actual compact radial profile and its first two ordinary
derivatives use the independently checked massive KG polynomial,
with Δ=k+4 from the actual internal harmonic mass. -/
theorem compact_profile_jet (k l n:ℕ){x:ℝ}(xp:0<x)(xh:x<1):
    HasDerivAt (mode (Delta k) l n) (modeD (Delta k) l n x) x∧
    HasDerivAt (deriv (mode (Delta k) l n)) (modeDD (Delta k) l n x) x∧
    radialJet (Delta k) (frequency k l n) l x
      (mode (Delta k) l n x) (modeD (Delta k) l n x) (modeDD (Delta k) l n x)=0:=
  ⟨actual_mode_first _ _ _ xp xh,actual_mode_second _ _ _ xp xh,physical_mode_radial _ _ _ xp xh⟩
theorem actual_compact_time_wave (k l n:ℕ){x:ℝ}(xp:0<x)(xh:x<1)(t:ℝ):
    let w:=frequency k l n
    let c:=cos (w*t)
    let p:=mode (Delta k) l n x
    let d:=modeD (Delta k) l n x
    let dd:=modeDD (Delta k) l n x
    4*x*(1-x)*(c*dd)+(8-4*x)*(c*d)-(-(w^2)*c*p)-
      (l:ℝ)*(l+2)/x*(c*p)-Delta k*(Delta k-4)/(1-x)*(c*p)=0:=by
  dsimp only
  have R:radialJet (Delta k) (frequency k l n) l x
      (mode (Delta k) l n x) (modeD (Delta k) l n x) (modeDD (Delta k) l n x)=0:=
    physical_mode_radial _ _ _ xp xh
  unfold radialJet at R
  linear_combination cos (frequency k l n*t)*R

/-- Genuine coordinate pullback's local first/second derivative jets,
expressed in terms of measured compact derivative values (independent
coordinate first and second derivatives in TensorBinding). This is
the transformed selected angular-wave jet, not a new harmonic
quantization assumption. -/
def pulledJet(L:ℝ)(k l n:ℕ)(v u:ℝ)(T:Tensor)(D:D1)(DD:D2):Jets:=
  let x:=compact L u
  let w:=frequency k l n
  let t:=globalTime L v u
  let p:=mode (Delta k) l n x
  let d:=modeD (Delta k) l n x
  let dd:=modeDD (Delta k) l n x
  let H:=cos (w*t)*p
  let Ht:= -w*sin (w*t)*p
  let Hx:=cos (w*t)*d
  let Htt:= -w^2*cos (w*t)*p
  let Htx:= -w*sin (w*t)*d
  let Hxx:=cos (w*t)*dd
  ⟨H,Ht/L,timeR L u*Ht+compactD L u*Hx,Htt/L^2,
    timeR L u*Htt/L+compactD L u*Htx/L,
    (timeR L u)^2*Htt+2*timeR L u*compactD L u*Htx+(compactD L u)^2*Hxx+
      timeRR L u*Ht+compactDD L u*Hx,T,D,DD⟩

theorem actual_massive_TT_pulled_jet {L u:ℝ}(lp:0<L)(up:0<u)(k l n:ℕ)(v:ℝ)
    (T:Tensor)(D:D1)(DD:D2)(tr:∑a:Fin 3,T a a=0)(symm:∀i j,T i j=T j i)
    (eig:∀i j,intrinsicRough (pulledJet L k l n v u T D DD) i j= -((l:ℝ)*(l+2)-2)*T i j)
    (i j:Fin 3):
    residual L u k (pulledJet L k l n v u T D DD) i j=0:=by
  rw [true_massive_angular_operator lp up _ l _ tr symm eig]
  unfold pulledJet
  dsimp only
  rw [true_massive_coordinate_transform lp up]
  have q:=compact_region lp up
  have H:=actual_compact_time_wave k l n q.1 q.2 (globalTime L v u)
  dsimp only at H
  rw [H,mul_zero,mul_zero,zero_mul]

theorem actual_energy_level(k l n:ℕ):frequency k l n=(k:ℝ)+4+l+2*n:=by
  unfold frequency omega Delta
  ring
#print axioms measured_internal_mass
#print axioms true_massive_coordinate_transform
#print axioms actual_massive_TT_pulled_jet
#print axioms actual_energy_level
end MassiveKK
end AdS5CFT4.Gauge.GlobalGraviton
