import AdS5CFT4.Perturbative.StringTransportODE
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
/-! # Reconstructed time derivative of the actual Dyson series
The triangular Banach generator propagates the vector and its time jet.
Local compactness bounds the derivative of each actual iterated integral;
the whole derivative series has an independent factorial majorant. -/
noncomputable section
namespace AdS5CFT4.Perturbative.StringLax.Ordered
open Set Filter MeasureTheory
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
abbrev Family (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]:=ℝ→ℝ→Op E
def lift (B D:Family E) (t s:ℝ):Op (E×E):=
  ((B t s).comp (ContinuousLinearMap.fst ℝ E E)).prod
    ((D t s).comp (ContinuousLinearMap.fst ℝ E E)+(B t s).comp (ContinuousLinearMap.snd ℝ E E))
theorem lift_apply (B D:Family E) (t s:ℝ) (v:E×E):
    lift B D t s v=(B t s v.1,D t s v.1+B t s v.2):=rfl
theorem continuous_lift {B D:Family E} (C:Continuous B.uncurry) (K:Continuous D.uncurry):
    Continuous (lift B D).uncurry:=by
  let f:=ContinuousLinearMap.fst ℝ E E;let g:=ContinuousLinearMap.snd ℝ E E
  have P:Continuous (fun p:ℝ×ℝ=>(B p.1 p.2).comp f):=C.clm_comp continuous_const
  have Q:Continuous (fun p:ℝ×ℝ=>(D p.1 p.2).comp f+(B p.1 p.2).comp g):=(K.clm_comp continuous_const).add (C.clm_comp continuous_const)
  exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (P.prodMk Q)
theorem joint_term {B:Family E} (C:Continuous B.uncurry) (v:E) (n:ℕ):
    Continuous (fun p:ℝ×ℝ=>term (B p.1) v n p.2):=by
  induction n with
  | zero=>exact continuous_const
  | succ n I=>
    let F:ℝ×ℝ→ℝ→E:=fun p s=>B p.1 s (term (B p.1) v n s)
    have A:Continuous F.uncurry:= (C.comp (continuous_fst.fst.prodMk continuous_snd)).clm_apply (I.comp (continuous_fst.fst.prodMk continuous_snd))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous A continuous_snd
def jetTerm (B D:Family E) (v:E) (n:ℕ) (t x:ℝ):E×E:=term (lift B D t) (v,0) n x
theorem joint_jet {B D:Family E} (C:Continuous B.uncurry) (K:Continuous D.uncurry) (v:E) (n:ℕ):
    Continuous (fun p:ℝ×ℝ=>jetTerm B D v n p.1 p.2):=joint_term (continuous_lift C K) (v,0) n
theorem first_jet {B D:Family E} (C:Continuous B.uncurry) (K:Continuous D.uncurry) (v:E) (n:ℕ) (t x:ℝ):
    (jetTerm B D v n t x).1=term (B t) v n x:=by
  induction n generalizing x with
  | zero=>rfl
  | succ n I=>
    have P:Continuous (lift B D t):=(continuous_lift C K).comp (continuous_const.prodMk continuous_id)
    have Q:Continuous (fun s=>lift B D t s (jetTerm B D v n t s)):=P.clm_apply (continuous_term P (v,0) n)
    change (ContinuousLinearMap.fst ℝ E E) (∫s in 0..x,lift B D t s (jetTerm B D v n t s))=_
    rw [←(ContinuousLinearMap.fst ℝ E E).intervalIntegral_comp_comm (Q.intervalIntegrable _ _)]
    change (∫s in 0..x,B t s (jetTerm B D v n t s).1)=_
    simp only [I,term]
theorem second_jet {B D:Family E} (C:Continuous B.uncurry) (K:Continuous D.uncurry) (v:E) (n:ℕ) (t x:ℝ):
    (jetTerm B D v (n+1) t x).2=
      ∫s in 0..x,D t s (term (B t) v n s)+B t s (jetTerm B D v n t s).2:=by
  have P:Continuous (lift B D t):=(continuous_lift C K).comp (continuous_const.prodMk continuous_id)
  have Q:Continuous (fun s=>lift B D t s (jetTerm B D v n t s)):=P.clm_apply (continuous_term P (v,0) n)
  change (ContinuousLinearMap.snd ℝ E E) (∫s in 0..x,lift B D t s (jetTerm B D v n t s))=_
  rw [←(ContinuousLinearMap.snd ℝ E E).intervalIntegral_comp_comm (Q.intervalIntegrable _ _)]
  change (∫s in 0..x,D t s (jetTerm B D v n t s).1+B t s (jetTerm B D v n t s).2)=_
  simp only [first_jet C K]
theorem parameter_term {B D:Family E} (C:Continuous B.uncurry) (K:Continuous D.uncurry)
    (H:∀t s,HasDerivAt (fun u=>B u s) (D t s) t) (v:E) (n:ℕ) (t x:ℝ):
    HasDerivAt (fun u=>term (B u) v n x) (jetTerm B D v n t x).2 t:=by
  induction n generalizing t x with
  | zero=>simpa [term,jetTerm] using hasDerivAt_const t v
  | succ n I=>
    rw [second_jet C K]
    let F:ℝ→ℝ→E:=fun u s=>B u s (term (B u) v n s)
    let G:ℝ→ℝ→E:=fun u s=>D u s (term (B u) v n s)+B u s (jetTerm B D v n u s).2
    have A:Continuous F.uncurry:=C.clm_apply (joint_term C v n)
    have A':Continuous G.uncurry:=(K.clm_apply (joint_term C v n)).add (C.clm_apply ((joint_jet C K v n).snd))
    obtain ⟨M,MB⟩:=(isCompact_Icc (a:=t-1) (b:=t+1) |>.prod isCompact_uIcc).bddAbove_image A'.norm.continuousOn
    have Mbound (u s:ℝ) (U:u∈Ioo (t-1) (t+1)) (S:s∈Ι (0:ℝ) x):‖G u s‖≤M:=
      MB ⟨(u,s),⟨⟨U.1.le,U.2.le⟩,uIoc_subset_uIcc S⟩,rfl⟩
    have V (u:ℝ):Continuous (F u):=A.comp (continuous_const.prodMk continuous_id)
    have W:Continuous (G t):=A'.comp (continuous_const.prodMk continuous_id)
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (a:=0) (b:=x) (μ:=volume)
      (F:=F) (F':=G) (bound:=fun _=>M) (Ioo_mem_nhds (by linarith:t-1<t) (by linarith:t<t+1))
      (.of_forall fun u=>(V u).aestronglyMeasurable) ((V t).intervalIntegrable _ _) W.aestronglyMeasurable
      (ae_of_all _ fun s S u U=>Mbound u s U S) intervalIntegrable_const
      (ae_of_all _ fun s _ u _=> (H u s).clm_apply (I u s))).2
def liftT (B D:Family E) (v:E) (t x:ℝ):E×E:=T (lift B D t) (v,0) x
theorem both {B D:Family E} (C:Continuous B.uncurry) (K:Continuous D.uncurry)
    (H:∀t s,HasDerivAt (fun u=>B u s) (D t s) t) (v:E) (t:ℝ) {x:ℝ} (X:0≤x):
    (liftT B D v t x).1=T (B t) v x ∧
    HasDerivAt (fun u=>T (B u) v x) (liftT B D v t x).2 t:=by
  have L:=continuous_lift C K
  obtain ⟨M,MB⟩:=(isCompact_Icc (a:=t-1) (b:=t+1) |>.prod (isCompact_Icc (a:=(0:ℝ)) (b:=x))).bddAbove_image L.norm.continuousOn
  let m:=max 0 M;have m0:0≤m:=le_max_left _ _
  have Mbound (u:ℝ) (U:u∈Icc (t-1) (t+1)) (s:ℝ) (S:s∈Icc 0 x):
      ‖lift B D u s‖≤m:=(MB ⟨(u,s),⟨U,S⟩,rfl⟩).trans (le_max_right _ _)
  have ht:t∈Icc (t-1) (t+1):=⟨by linarith,by linarith⟩
  have J:Summable (fun n=>jetTerm B D v n t x):=sum m0 (Mbound t ht) (v,0) (show x∈Icc 0 x from ⟨X,le_rfl⟩)
  have F (u:ℝ) (U:u∈Icc (t-1) (t+1)) (n:ℕ):
      ‖(jetTerm B D v n u x).2‖≤‖(v,(0:E))‖*bound m x n:=
    (norm_snd_le _).trans (uniform m0 (Mbound u U) (v,0) n ⟨X,le_rfl⟩)
  have M0:(liftT B D v t x).1=T (B t) v x:=by
    unfold liftT T
    change ContinuousLinearMap.fst ℝ E E (∑'n,jetTerm B D v n t x)=_
    rw [ContinuousLinearMap.map_tsum _ J];change (∑'n,(jetTerm B D v n t x).1)=_;simp only [first_jet C K]
  refine ⟨M0,?_⟩
  have H1:Summable (fun n=>term (B t) v n x):=by
    simp_rw [←first_jet C K];exact (ContinuousLinearMap.fst ℝ E E).summable J
  have P:=hasDerivAt_tsum_of_isPreconnected (summable_bound (v,(0:E)) m x) (t:=Ioo (t-1) (t+1))
    isOpen_Ioo isPreconnected_Ioo (fun n u _=>parameter_term C K H v n u x)
    (fun n u U=>F u ⟨U.1.le,U.2.le⟩ n) (show t∈Ioo (t-1) (t+1) from ⟨by linarith,by linarith⟩)
    H1 (show t∈Ioo (t-1) (t+1) from ⟨by linarith,by linarith⟩)
  unfold liftT T
  change HasDerivAt _ (ContinuousLinearMap.snd ℝ E E (∑'n,jetTerm B D v n t x)) t
  rw [ContinuousLinearMap.map_tsum _ J];exact P
theorem response {B D:Family E} (C:Continuous B.uncurry) (K:Continuous D.uncurry)
    (H:∀t s,HasDerivAt (fun u=>B u s) (D t s) t) (v:E) (t:ℝ) {R:ℝ} (R0:0≤R) {x:ℝ} (X:x∈Icc 0 R):
    HasDerivWithinAt (fun s=>(liftT B D v t s).2)
      (D t x (T (B t) v x)+B t x (liftT B D v t x).2) (Icc 0 R) x:=by
  have C1:Continuous (lift B D t):=(continuous_lift C K).comp (continuous_const.prodMk continuous_id)
  have J:=(ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt x (on_interval C1 R0 (v,0) X)
  simpa [Function.comp_def,liftT,lift_apply,←(both C K H v t X.1).1] using J
end AdS5CFT4.Perturbative.StringLax.Ordered
#print axioms AdS5CFT4.Perturbative.StringLax.Ordered.both
#print axioms AdS5CFT4.Perturbative.StringLax.Ordered.response
