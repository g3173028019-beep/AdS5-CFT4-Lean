import AdS5CFT4.Perturbative.DynamicShortCycle

/-! # Actual length-changing protected vector through the two-loop energy

Subtract the common bare dimension 3. The normalized Q descent of the
mixed length-two state has coefficient (1,√2 g/3) at the displayed orders;
the diagonal length-two contact is parameterized by ε before imposing the
known short-state prescription. No full higher-order supercharge, finite-N
loop operator, or exact protected eigenvector follows from truncation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DynamicShort
open Real Filter
open scoped Topology
set_option linter.unusedSimpArgs false

def packetF (x:ℝ) : F2 := fun α β=>x*eps2 α β
def packetB (y:ℝ) : B3 := fun a b c=>y*eps3 a b c

def fullF (g:ℝ) (f:F2) (b:B3) : F2 := fun α β=>
  g^2*H2F f α β+g^3*toF b α β+g^4*H4F f α β
def fullB (g:ℝ) (f:F2) (b:B3) : B3 := fun a b' c=>
  g^2*H2B b a b' c+g^3*toB f a b' c+g^4*H4B b a b' c

theorem packetF_action (g x y:ℝ) (α β:Fin 2) :
    fullF g (packetF x) (packetB y) α β=
      (6*g^4*x-9*Real.sqrt 2*g^3*y)*eps2 α β := by
  have L: H2F (packetF x) α β=0 := by
    unfold H2F packetF
    rw [antisymF α β]
    ring
  have M: H4F (packetF x) α β=6*x*eps2 α β := by
    unfold H4F packetF
    rw [antisymF α β]
    ring
  have S: toF (packetB y) α β=y*toF eps3 α β := by
    unfold toF packetB cycB
    have T (a b c:Fin 3) :
        eps3 a b c*(y*eps3 a b c+y*eps3 b c a+y*eps3 c a b)=
          y*(eps3 a b c*(eps3 a b c+eps3 b c a+eps3 c a b)) := by ring
    simp only [T,Finset.mul_sum]
    ring
  rw [fullF,L,M,S,H3_B]
  ring

theorem packetB_action (g x y:ℝ) (a b c:Fin 3) :
    fullB g (packetF x) (packetB y) a b c=
      (-2*Real.sqrt 2*g^3*x+(6*g^2-18*g^4)*y)*eps3 a b c := by
  have L: H2B (packetB y) a b c=6*y*eps3 a b c := by
    unfold H2B packetB
    rw [trans12B a b c,trans23B a b c,trans13B a b c]
    ring
  have M: H4B (packetB y) a b c= -18*y*eps3 a b c := by
    unfold H4B packetB
    rw [trans12B a b c,trans23B a b c,cyclicB b c a,cyclicB a b c]
    ring
  have S: toB (packetF x) a b c=x*toB eps2 a b c := by
    unfold toB packetF cycF
    have T (α β:Fin 2) :
        eps2 α β*(x*eps2 α β-x*eps2 β α)=x*(eps2 α β*(eps2 α β-eps2 β α)) := by ring
    simp only [T,Finset.mul_sum]
    ring
  rw [fullB,L,M,S,H3_F]
  ring

abbrev Coeff := Fin 2→ℝ
def ham (e g:ℝ) (v:Coeff) : Coeff :=
  ![e*g^4*v 0-9*Real.sqrt 2*g^3*v 1,
    -2*Real.sqrt 2*g^3*v 0+(6*g^2-18*g^4)*v 1]

/-- The free leading cyclic Wick Gram is diagonal, not the ordinary Euclidean
metric on the two unnormalized trace components. -/
def inner (u v:Coeff) := 4*u 0*v 0+18*u 1*v 1
theorem actual_gram (u v:Coeff) : inner u v=inner v u := by unfold inner;ring
theorem self_adjoint (e g:ℝ) (u v:Coeff) : inner (ham e g u) v=inner u (ham e g v) := by
  simp [inner,ham]
  ring

def descended (g:ℝ) : Coeff := ![1,Real.sqrt 2/3*g]
theorem normalized_Q (g:ℝ) (α β:Fin 2) (a b c:Fin 3) :
    2*cycF Q0raw α β=cycF (packetF (descended g 0)) α β ∧
    2*g*cycB Q1raw a b c=cycB (packetB (descended g 1)) a b c := by
  rw [Q0_descendant,Q1_descendant]
  have s:Real.sqrt 2≠0:=by positivity
  constructor
  · simp [descended,packetF,cycF];ring
  · unfold packetB cycB descended
    simp
    field_simp [s]
    linear_combination -g*(eps3 a b c+eps3 b c a+eps3 c a b)*Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)

theorem protected_residual (e g:ℝ) :
    ham e g (descended g)=![(e-6)*g^4,-6*Real.sqrt 2*g^5] := by
  funext i
  fin_cases i <;> simp [ham,descended]
  · linear_combination -3*g^4*Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  · ring

theorem short_contact_necessary {e g:ℝ} (h:g≠0) :
    ham e g (descended g) 0=0 ↔ e=6 := by
  rw [protected_residual]
  simp [h]
  constructor <;> intro x <;> linarith

theorem actual_protected_to_order4 (g:ℝ) :
    ham 6 g (descended g)=![0,-6*Real.sqrt 2*g^5] := by rw [protected_residual];norm_num

/-- The exact small branch of the *truncated* anomalous dimension. The
quantity E(g)/g⁴ has a genuine two-sided punctured limit, rather than an
uncontrolled expansion at a degenerate g=0 eigenspace. -/
def trScaled (e g:ℝ) := 6+(e-18)*g^2
def discr (e g:ℝ) := (e*g^2-(6-18*g^2))^2+144*g^2
def detScaled (e g:ℝ) := g^2*(6*e-36-18*e*g^2)
def lowScaled (e g:ℝ) := (trScaled e g-Real.sqrt (discr e g))/2
def smallEnergy (e g:ℝ) := g^2*lowScaled e g

theorem discr_identity (e g:ℝ) : (trScaled e g)^2-discr e g=4*detScaled e g := by
  unfold trScaled discr detScaled
  ring

theorem characteristic (e g:ℝ) :
    (e*g^2-lowScaled e g)*(6-18*g^2-lowScaled e g)-36*g^2=0 := by
  have h:=Real.sq_sqrt (show 0≤discr e g by unfold discr;positivity)
  unfold discr at h
  unfold lowScaled trScaled discr
  linear_combination h/4

theorem low_energy (e:ℝ) :
    Tendsto (fun g:ℝ=>smallEnergy e g/g^4) (𝓝[≠] 0) (𝓝 (e-6)) := by
  let F:=fun g:ℝ=>2*(6*e-36-18*e*g^2)/(trScaled e g+Real.sqrt (discr e g))
  have hc : Continuous (fun g:ℝ=>trScaled e g+Real.sqrt (discr e g)):=by unfold trScaled discr;fun_prop
  have z : trScaled e 0+Real.sqrt (discr e 0)=12:=by
    simp [trScaled,discr]
    norm_num
  have p : 0<trScaled e 0+Real.sqrt (discr e 0):=by rw [z];norm_num
  have F0 : F 0=e-6 := by
    unfold F
    rw [z]
    ring
  have C : ContinuousAt F 0 := by
    unfold F
    exact (by fun_prop : ContinuousAt (fun g:ℝ=>2*(6*e-36-18*e*g^2)) 0).div hc.continuousAt p.ne'
  have T : Tendsto F (𝓝[≠] 0) (𝓝 (e-6)):=F0 ▸ C.tendsto.mono_left nhdsWithin_le_nhds
  have pos : ∀ᶠ g:ℝ in 𝓝[≠] 0,0<trScaled e g+Real.sqrt (discr e g):=
    (hc.continuousAt.tendsto.eventually (Ioi_mem_nhds p)).filter_mono nhdsWithin_le_nhds
  have ne : ∀ᶠ g:ℝ in 𝓝[≠] 0,g≠0:=self_mem_nhdsWithin
  apply T.congr'
  filter_upwards [pos,ne] with g P N
  have R:lowScaled e g*(trScaled e g+Real.sqrt (discr e g))=2*detScaled e g := by
    unfold lowScaled
    linear_combination (discr_identity e g)/2-
      (Real.sq_sqrt (show 0≤discr e g by unfold discr;positivity))/2
  have Q:= (eq_div_iff P.ne').2 R
  rw [smallEnergy,Q]
  unfold F detScaled
  field_simp [N,P.ne'] <;> ring

end AdS5CFT4.Perturbative.DynamicShort
#print axioms AdS5CFT4.Perturbative.DynamicShort.packetF_action
#print axioms AdS5CFT4.Perturbative.DynamicShort.packetB_action
#print axioms AdS5CFT4.Perturbative.DynamicShort.normalized_Q
#print axioms AdS5CFT4.Perturbative.DynamicShort.short_contact_necessary
#print axioms AdS5CFT4.Perturbative.DynamicShort.low_energy
