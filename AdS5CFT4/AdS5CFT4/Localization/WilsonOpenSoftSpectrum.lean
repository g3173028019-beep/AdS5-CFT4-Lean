import AdS5CFT4.Localization.WilsonOpenSoftBoundary
import AdS5CFT4.Localization.WilsonOpenSoftBES
import AdS5CFT4.Localization.WilsonOpenSpectrum
/-! True first boundary-induced soft-momentum shift of an actual
one-impurity ABA root at each fixed finite g. The large-L and
fixed-j limits commute only within this selected asymptotic
equation; no statement about genuine wrapping corrections. -/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.WilsonOpen
open Perturbative.BES Perturbative.MagnonRep
local notation "posZero" => 𝓝[>] (0:ℝ)

theorem actual_correction_soft(g:ℝ):
    Tendsto (fun p=>correction g p/p^3) posZero (𝓝 (4*g^2*(1+moment g))):=by
  have H:=((actual_rat_soft g).sub ((actual_boundary_soft g).const_mul 2)).sub ((actual_bulk_soft g).const_mul 2)
  have E:4*g^2-2*(-2*g^2*moment g)-2*0=4*g^2*(1+moment g):=by ring
  rw [E] at H
  apply H.congr
  intro p
  unfold correction
  ring

def rootOK(g:ℝ)(n j:ℕ)(p:ℝ):Prop:=p∈Ioo 0 π ∧ count g n p=2*π*(j:ℝ) ∧ source g n p=1

theorem actual_root_selector{g:ℝ}(G:0<g)(j:ℕ)(J:0 < j):
    ∃ p:ℕ→ℝ,∀ᶠ n in atTop,rootOK g n j (p n):=by
  classical
  let p:ℕ→ℝ:=fun n=>if H:∃ x,rootOK g n j x then Classical.choose H else 0
  refine ⟨p,?_⟩
  have T:∀ᶠ n:ℕ in atTop,cap g/2<(n:ℝ):=tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [T,eventually_gt_atTop j] with n N H
  have E:∃x,rootOK g n j x:=(mode_unique G n j (by linarith) J H).exists
  dsimp [p]
  rw [dif_pos E]
  exact Classical.choose_spec E

lemma actual_root_zero{g:ℝ}{j:ℕ}{p:ℕ→ℝ}(P:∀ᶠ n in atTop,rootOK g n j (p n)):
    Tendsto p atTop posZero:=by
  have Ntop:Tendsto (fun n:ℕ=>2*(n:ℝ)-cap g) atTop atTop:=by
    apply tendsto_atTop.mpr
    intro b
    have T:∀ᶠ n:ℕ in atTop,(b+cap g)/2≤(n:ℝ):=tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [T] with n N
    linarith
  have F:Tendsto (fun n:ℕ=>2*π*(j:ℝ)/(2*(n:ℝ)-cap g)) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp Ntop)
  have K:∀ᶠ n:ℕ in atTop,0<2*(n:ℝ)-cap g:=Ntop.eventually (eventually_gt_atTop 0)
  have A:∀ᶠ n:ℕ in atTop,0≤p n:=P.mono (fun _ X=>X.1.1.le)
  have B:∀ᶠ n:ℕ in atTop,p n≤2*π*(j:ℝ)/(2*(n:ℝ)-cap g):=by
    filter_upwards [P,K] with n X N
    have U:=correction_lip g (p n) 0
    rw [correction_zero,sub_zero,sub_zero,abs_of_pos X.1.1] at U
    have E:=X.2.1
    unfold count at E
    apply (le_div_iff₀ N).mpr
    linarith [(abs_le.mp U).1]
  exact tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero' A B F,P.mono (fun _ X=>X.1.1)⟩

lemma actual_root_first{g:ℝ}{j:ℕ}{p:ℕ→ℝ}(P:∀ᶠ n in atTop,rootOK g n j (p n)):
    Tendsto (fun n:ℕ=>(n:ℝ)*p n) atTop (𝓝 (π*(j:ℝ))):=by
  have T:Tendsto p atTop (𝓝 0):=(actual_root_zero P).mono_right nhdsWithin_le_nhds
  have A: Tendsto (fun n:ℕ=>correction g (p n)/p n^3) atTop (𝓝 (4*g^2*(1+moment g))):=(actual_correction_soft g).comp (actual_root_zero P)
  have B:Tendsto (fun n:ℕ=>correction g (p n)) atTop (𝓝 0):=by
    have C:=A.mul (T.pow 3)
    norm_num at C
    apply C.congr'
    filter_upwards [P] with n X
    exact div_mul_cancel₀ _ (pow_ne_zero _ (ne_of_gt X.1.1))
  have F:Tendsto (fun n:ℕ=>π*(j:ℝ)-correction g (p n)/2) atTop (𝓝 (π*(j:ℝ))):=by
    simpa only [zero_div,sub_zero] using tendsto_const_nhds.sub (B.div_const 2)
  apply F.congr'
  filter_upwards [P] with n X
  have E:=X.2.1
  unfold count at E
  linarith

theorem actual_soft_root_shift{g:ℝ}{j:ℕ}{p:ℕ→ℝ}(P:∀ᶠ n in atTop,rootOK g n j (p n)):
    Tendsto (fun n:ℕ=>(n:ℝ)^3*((n:ℝ)*p n-π*(j:ℝ))) atTop
      (𝓝 (-2*g^2*(1+moment g)*(π*(j:ℝ))^3)):=by
  have A: Tendsto (fun n:ℕ=>correction g (p n)/p n^3) atTop (𝓝 (4*g^2*(1+moment g))):=(actual_correction_soft g).comp (actual_root_zero P)
  have B:=(actual_root_first P).pow 3
  have H:= (B.mul A).const_mul (-1/2)
  rw [show (-1/2:ℝ)*((π*(j:ℝ))^3*(4*g^2*(1+moment g)))= -2*g^2*(1+moment g)*(π*(j:ℝ))^3 by ring] at H
  apply H.congr'
  filter_upwards [P] with n X
  have E:=X.2.1
  unfold count at E
  rw [show (n:ℝ)*p n-π*(j:ℝ)= -correction g (p n)/2 by linarith]
  change (-1/2:ℝ)*(((n:ℝ)*p n)^3*(correction g (p n)/p n^3))=_
  field_simp [ne_of_gt X.1.1]
  <;>ring

#print axioms actual_root_selector
#print axioms actual_soft_root_shift
end AdS5CFT4.Localization.WilsonOpen
