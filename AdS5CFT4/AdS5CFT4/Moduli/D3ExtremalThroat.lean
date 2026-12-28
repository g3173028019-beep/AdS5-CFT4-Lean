import AdS5CFT4.Moduli.D3ChargedThermo

/-! Extremal near-horizon limit of the *original* charged EF metric
and gauge potential. This is a tensor limit against all five-dimensional
tangent pairs, followed by a real coordinate change to AdS₂ Poincaré
form and an explicit log gauge transformation; no IR metric is assumed. -/
noncomputable section
namespace AdS5CFT4.Moduli.Charge
open Black Black.Ix Filter Set
open scoped Topology BigOperators

theorem extremal_factor {L H : ℝ} (hL : 0<L) (hH : 0<H) {a : ℝ}
    (ext : a^2*L^2=6*H^6) {u : ℝ} (hu : 0<u) :
    blackF L (horizonM L H a) a u=(u-H)^2*(u+H)^2*(u^2+2*H^2)/(L^2*u^4) := by
  have ha : a^2=6*H^6/L^2 := (eq_div_iff (by positivity)).2 ext
  unfold blackF horizonM; rw [ha]; field_simp; ring

def fullPair (L u f : ℝ) (V W : Ix→ℝ) :=
  sum5 (fun i ↦ sum5 (fun j ↦ metric L u f i j * V i * W j))
def tangentZoom (ε : ℝ) (V : Ix→ℝ) : Ix→ℝ | v=>V v/ε | r=>ε*V r | x i=>V (x i)
def throatPair (L H y : ℝ) (V W : Ix→ℝ) :=
  -(12*y^2/L^2)*V v*W v + V v*W r + V r*W v +
   H^2/L^2*(∑ i : Fin 3, V (x i)*W (x i))

theorem full_pair_components (L u f : ℝ) (V W : Ix→ℝ) :
    fullPair L u f V W = -f*V v*W v+V v*W r+V r*W v+
      u^2/L^2*(∑ i : Fin 3,V (x i)*W (x i)) := by
  simp [fullPair,sum5,metric,ite_mul,Finset.mul_sum]
  ring

theorem actual_extremal_limit {L H : ℝ} (hL : 0<L) (hH : 0<H) {a : ℝ}
    (ext : a^2*L^2=6*H^6) (y : ℝ) (hy : 0<y) (V W : Ix→ℝ) :
    Tendsto (fun ε ↦ fullPair L (H+ε*y) (blackF L (horizonM L H a) a (H+ε*y))
       (tangentZoom ε V) (tangentZoom ε W)) (𝓝[>] 0) (𝓝 (throatPair L H y V W)) ∧
    Tendsto (fun ε ↦ phi H a (H+ε*y)/L*(tangentZoom ε V v)) (𝓝[>] 0)
       (𝓝 (2*a/(L*H^3)*y*V v)) := by
  let B := fun u : ℝ ↦ (u+H)^2*(u^2+2*H^2)/(L^2*u^4)
  let A := fun u : ℝ ↦ a*(u+H)/(L*H^2*u^2)
  have db : ContinuousAt B H := by unfold B; fun_prop (disch := positivity)
  have da : ContinuousAt A H := by unfold A; fun_prop (disch := positivity)
  have hu : Tendsto (fun ε : ℝ ↦ H+ε*y) (𝓝[>] 0) (𝓝 H) := by
    convert ((tendsto_const_nhds (x:=H)).add (tendsto_id.mul_const y)).mono_left nhdsWithin_le_nhds using 2 <;> simp
  let tail := ∑i : Fin 3,V (x i)*W (x i)
  let normPair := fun u : ℝ ↦ -y^2*B u*V v*W v+V v*W r+V r*W v+u^2/L^2*tail
  have cpair : ContinuousAt normPair H := by unfold normPair; fun_prop
  have atH : normPair H=throatPair L H y V W := by
    unfold normPair B throatPair tail; field_simp; ring
  let normA := fun u ↦ A u*y*V v
  have ca : ContinuousAt normA H := by unfold normA; fun_prop
  have aH : normA H=2*a/(L*H^3)*y*V v := by unfold normA A; field_simp; ring
  rw [←atH,←aH]
  constructor
  · apply (cpair.tendsto.comp hu).congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0<ε at hε
    have hr : 0<H+ε*y := by positivity
    rw [full_pair_components,extremal_factor hL hH ext hr]
    simp [Function.comp_apply,normPair,B,tangentZoom,tail]
    field_simp [hr.ne',hε.ne',hL.ne'] <;> ring
  · apply (ca.tendsto.comp hu).congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0<ε at hε
    have hr : 0<H+ε*y := by positivity
    simp [Function.comp_apply,normA,A,phi,tangentZoom]
    field_simp [hr.ne',hε.ne',hL.ne',hH.ne'] <;> ring

def ellSq (L : ℝ) := L^2/12
def eIR (L H a : ℝ) := 2*a*ellSq L/(L*H^3)
def poincareVel (L z dt dz : ℝ) (w : Fin 3→ℝ) : Ix→ℝ
  | v=>dt-dz | r=> -(ellSq L/z^2)*dz | x i=>w i

theorem throat_Poincare_and_gauge {L H z : ℝ} (hL : 0<L) (hH : 0<H) (hz : 0<z) (a : ℝ)
    (dt dz dT dZ : ℝ) (s t : Fin 3→ℝ) :
    throatPair L H (ellSq L/z) (poincareVel L z dt dz s) (poincareVel L z dT dZ t)=
      (ellSq L/z^2)*(-dt*dT+dz*dZ)+(H/L)^2*(∑ i : Fin 3,s i*t i) ∧
    (2*a/(L*H^3))*(ellSq L/z)*(dt-dz)+
       deriv (fun z ↦ eIR L H a*Real.log z) z*dz=eIR L H a/z*dt := by
  have dl : deriv (fun z ↦ eIR L H a*Real.log z) z =eIR L H a/z := by
    convert ((Real.hasDerivAt_log hz.ne').const_mul (eIR L H a)).deriv using 1 <;> ring
  rw [dl]
  constructor <;> simp [throatPair,poincareVel,ellSq,eIR] <;> field_simp <;> ring

theorem universal_IR_field {L H : ℝ} (hL : 0<L) (hH : 0<H) {a : ℝ}
    (ext : a^2*L^2=6*H^6) : (eIR L H a)^2=1/6 := by
  unfold eIR ellSq
  field_simp
  linarith

#print axioms actual_extremal_limit
#print axioms throat_Poincare_and_gauge
#print axioms universal_IR_field
end AdS5CFT4.Moduli.Charge
