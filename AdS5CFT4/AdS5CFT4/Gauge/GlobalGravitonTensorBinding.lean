import AdS5CFT4.Gauge.GlobalGravitonTensorWave
import AdS5CFT4.Gauge.GlobalGravitonTensorCurvature
import AdS5CFT4.Moduli.GlobalKGEquation
/-! Original angular TT Einstein equation in global AdS5, including
the actual rough covariant wave and the original tidal contraction.
Under TT conditions the Einstein-shifted Ricci variation is
−(∇²h+2Riem·h)/2 (general tensor identity previously proved in
IIBKKTensorLichnerowicz). The actual angular rough eigenvalue
ℓ(ℓ+2)−2 is that of S³ TT harmonics; not a KK scalar eigenvalue.
The warp terms and curvature cancel to give the massless scalar
radial equation. The metric coordinate transform is then applied
at the jet level, prior to choosing actual mode functions. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalGraviton
open AdS5CFT4.Moduli.Black
open AdS5CFT4.Moduli.Black.Ix
open AdS5CFT4.Moduli.Global (F FD)
open Finset Real
open scoped BigOperators
open AdS5CFT4.Moduli.GlobalKG (radialJet)

def tensorResidual(L u:ℝ)(J:Jets)(i j:Fin 3):ℝ:=
    roughAngular u (F L 0 u) (FD L 0 u) J i j+
      2*angularTidal u (F L 0 u) (FD L 0 u) J.H J.T i j
def efScalarJet(L u:ℝ)(l:ℕ)(H Hv Hr Hvr Hrr:ℝ):ℝ:=
    2*Hvr+F L 0 u*Hrr+FD L 0 u*Hr+
      3/u*(Hv+F L 0 u*Hr)-(l:ℝ)*(l+2)/u^2*H
theorem actual_TT_tensor_wave {L u:ℝ}(lp:0<L)(hu:0<u)(J:Jets)(l:ℕ)
    (tr:∑k:Fin 3,J.T k k=0)(symm:∀i j,J.T i j=J.T j i)
    (eig:∀i j,intrinsicRough J i j= -((l:ℝ)*(l+2)-2)*J.T i j)(i j:Fin 3):
    tensorResidual L u J i j=
      u^2*efScalarJet L u l J.H J.Hv J.Hr J.Hvr J.Hrr*J.T i j:=by
  rw [tensorResidual,actual_rough_angular hu,masszero_tidal lp hu _ _ tr symm,eig]
  unfold h efScalarJet F FD
  field_simp [lp.ne',hu.ne'] <;>ring

/-- x(r)=r²/(L²+r²) and τ(v,r)=v/L−arctan(r/L), the genuine
static-clock and areal-coordinate change of the mass-zero EF chart.
The following are the coordinate jets used in the scalar wave
transformation; no guessed oscillator frequency is inserted. -/
def compact(L u:ℝ):ℝ:=u^2/(L^2+u^2)
def compactD(L u:ℝ):ℝ:=2*L^2*u/(L^2+u^2)^2
def compactDD(L u:ℝ):ℝ:=2*L^2*(L^2-3*u^2)/(L^2+u^2)^3
def timeR(L u:ℝ):ℝ:= -1/(L*F L 0 u)
def timeRR(L u:ℝ):ℝ:= FD L 0 u/(L*(F L 0 u)^2)
def globalTime(L v u:ℝ):ℝ:=v/L-arctan (u/L)

theorem compact_region {L u:ℝ}(lp:0<L)(hu:0<u):0<compact L u∧compact L u<1:=by
  unfold compact
  have P:0<L^2+u^2:=by positivity
  constructor
  · positivity
  · apply (div_lt_iff₀ P).2
    nlinarith [sq_pos_of_pos lp]

theorem actual_compact_first {L u:ℝ}(lp:0<L)(hu:0<u):
    HasDerivAt (compact L) (compactD L u) u:=by
  have A:0<L^2+u^2:=by positivity
  have h:HasDerivAt (fun r:ℝ=>L^2+r^2) (2*u) u:=by
    simpa using ((hasDerivAt_id u).pow 2).const_add (L^2)
  have E:=((hasDerivAt_id u).pow 2).div h A.ne'
  convert E using 1
  · rfl
  · unfold compactD
    simp only [id_eq,one_mul,mul_one,Pi.pow_apply]
    field_simp [A.ne'] <;>ring

theorem actual_compact_second {L u:ℝ}(lp:0<L)(hu:0<u):
    HasDerivAt (compactD L) (compactDD L u) u:=by
  have A:0<L^2+u^2:=by positivity
  have h:HasDerivAt (fun r:ℝ=>L^2+r^2) (2*u) u:=by
    simpa using ((hasDerivAt_id u).pow 2).const_add (L^2)
  have E:=((hasDerivAt_id u).const_mul (2*L^2)).div (h.pow 2) (pow_ne_zero 2 A.ne')
  convert E using 1
  · rfl
  · unfold compactDD
    simp only [id_eq,one_mul,mul_one,Pi.pow_apply]
    field_simp [A.ne'] <;>ring

theorem actual_time_r {L u v:ℝ}(lp:0<L)(hu:0<u):
    HasDerivAt (globalTime L v) (timeR L u) u:=by
  have A:0<L^2+u^2:=by positivity
  have H:HasDerivAt (fun r:ℝ=>r/L) (1/L) u:=by
    simpa using (hasDerivAt_id u).div_const L
  have E:=(hasDerivAt_const u (v/L)).sub H.arctan
  convert E using 1
  · rfl
  · unfold timeR F
    simp only [zero_div,sub_zero,id_eq]
    field_simp [lp.ne',A.ne'] <;>ring

theorem actual_time_rr {L u:ℝ}(lp:0<L)(hu:0<u):
    HasDerivAt (timeR L) (timeRR L u) u:=by
  have fp:0<F L 0 u:=by unfold F; simp; positivity
  have H:=(AdS5CFT4.Moduli.Global.dF L 0 hu).const_mul L
  have E:=(hasDerivAt_const u (-1:ℝ)).div H (mul_ne_zero lp.ne' fp.ne')
  convert E using 1
  · rfl
  · unfold timeRR
    field_simp [lp.ne',fp.ne'] <;>ring

/-- Literal coordinate first/second jets of H(τ,x) in the EF frame.
The τ-derivation contributes to the two mixed terms; they cancel in
the actual Einstein angular equation. -/
theorem actual_wave_transform {L u:ℝ}(lp:0<L)(hu:0<u)(l:ℕ)
    (H Ht Hx Htt Htx Hxx:ℝ):
    efScalarJet L u l H (Ht/L) (timeR L u*Ht+compactD L u*Hx)
      (timeR L u*Htt/L+compactD L u*Htx/L)
      ((timeR L u)^2*Htt+2*timeR L u*compactD L u*Htx+
        (compactD L u)^2*Hxx+timeRR L u*Ht+compactDD L u*Hx)=
    (1-compact L u)/L^2*
      (4*compact L u*(1-compact L u)*Hxx+(8-4*compact L u)*Hx-Htt-
        (l:ℝ)*(l+2)/compact L u*H):=by
  have A:0<L^2+u^2:=by positivity
  unfold efScalarJet compact compactD compactDD timeR timeRR F FD
  simp only [zero_div,zero_mul,sub_zero,add_zero]
  field_simp [lp.ne',hu.ne',A.ne'] <;>ring

#print axioms actual_TT_tensor_wave
#print axioms actual_compact_first
#print axioms actual_compact_second
#print axioms actual_time_r
#print axioms actual_time_rr
#print axioms actual_wave_transform
end AdS5CFT4.Gauge.GlobalGraviton
