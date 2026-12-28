import AdS5CFT4.Perturbative.QSCParameterHighLimit
import AdS5CFT4.Perturbative.QSCGlobalUpperTransport

/-! Joint continuity of the actual downward transport
from a common high source chart to the whole physical
upper domain. Every neighborhood uses one finite height
choice, already known irrelevant by true transport. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix Set Metric
open scoped Matrix.Norms.Operator Topology

variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

def paramUpper(E:Type*):Set (E × ℂ):=Set.univ ×ˢ {z:ℂ|0<z.im}

theorem paramUpper_open:IsOpen (paramUpper E):=isOpen_univ.prod (isOpen_lt continuous_const Complex.continuous_im)

theorem paramUpper_up_map(t:ℝ)(T:0≤t):
    MapsTo (fun q:E × ℂ  =>  (q.1,q.2+(t:ℂ)*I)) (paramUpper E) (paramUpper E):=by
  intro q Q
  refine ⟨Set.mem_univ _,?_⟩
  change 0<(q.2+(t:ℂ)*I).im
  rw [up_im]
  have H:0<q.2.im:=Q.2
  linarith

theorem param_zTransfer_upper(P R:E  →  ℂ  →  Vec4)
    (PC:ContinuousOn (fun q:E × ℂ  =>  P q.1 q.2) (paramUpper E))
    (RC:ContinuousOn (fun q:E × ℂ  =>  R q.1 q.2) (paramUpper E)):
    ContinuousOn (fun q:E × ℂ  =>  zTransfer (P q.1) (R q.1) q.2) (paramUpper E):=by
  let v:E × ℂ  →  E × ℂ:=fun q  =>  (q.1,q.2+((1/2:ℝ):ℂ)*I)
  have V:Continuous v:=paramUp_continuous (1/2)
  have M:MapsTo v (paramUpper E) (paramUpper E):=paramUpper_up_map _ (by norm_num)
  have C:=U_continuousOn _ _ (PC.comp V.continuousOn M) (RC.comp V.continuousOn M)
  convert C using 1
  funext q
  unfold zTransfer v
  congr 3 <;> push_cast <;> ring

theorem param_zChain_upper(P R:E  →  ℂ  →  Vec4)
    (PC:ContinuousOn (fun q:E × ℂ  =>  P q.1 q.2) (paramUpper E))
    (RC:ContinuousOn (fun q:E × ℂ  =>  R q.1 q.2) (paramUpper E))(n:ℕ):
    ContinuousOn (fun q:E × ℂ  =>  zChain (P q.1) (R q.1) q.2 n) (paramUpper E):=by
  induction n with
  | zero  =>  exact continuousOn_const
  | succ n ih => 
    let V:E × ℂ → E × ℂ:=fun q => (q.1,rising q.2 n)
    have VC:Continuous V:=by simpa [V,rising] using paramUp_continuous (E:=E) (n:ℝ)
    have M:MapsTo V (paramUpper E) (paramUpper E):=by
      simpa [V,rising] using paramUpper_up_map (E:=E) (n:ℝ) (by positivity)
    let D:E × ℂ → Mat4:=fun q => zTransfer (P q.1) (R q.1) q.2
    have C:ContinuousOn D (paramUpper E):=param_zTransfer_upper P R PC RC
    have T:ContinuousOn (D ∘ V) (paramUpper E):=C.comp VC.continuousOn M
    have J:ContinuousOn (fun q:E × ℂ => zChain (P q.1) (R q.1) q.2 n*(D ∘ V) q) (paramUpper E):=ih.mul T
    exact J

theorem param_extend_cont(P R:E  →  ℂ  →  Vec4)(Q:E  →  ℂ  →  Mat4)(H:ℝ)
    (PC:ContinuousOn (fun q:E × ℂ  =>  P q.1 q.2) (paramUpper E))
    (RC:ContinuousOn (fun q:E × ℂ  =>  R q.1 q.2) (paramUpper E))
    (QC:ContinuousOn (fun q:E × ℂ  =>  Q q.1 q.2) (Set.univ ×ˢ {z:ℂ|Above H z}))
    (F:∀x z,Above H z → Q x z=zTransfer (P x) (R x) z*Q x (z+I)):
    ContinuousOn (fun q:E × ℂ  =>  extendUpper (P q.1) (R q.1) (Q q.1) H q.2) (paramUpper E):=by
  intro q qU
  let n:=heightIndex H q.2
  let V:E × ℂ  →  E × ℂ:=fun p  =>  (p.1,rising p.2 n)
  let W:Set (E × ℂ):=paramUpper E ∩ (V ⁻¹' (Set.univ ×ˢ {z:ℂ|Above H z}))
  have VC:Continuous V:=by simpa [V,rising] using paramUp_continuous (E:=E) (n:ℝ)
  have WO:IsOpen W:=paramUpper_open.inter ((isOpen_univ.prod (above_open H)).preimage VC)
  have qW:q∈W:=⟨qU,⟨Set.mem_univ _,heightIndex_spec H q.2⟩⟩
  have A:ContinuousOn (fun p:E × ℂ  =>  Q p.1 (rising p.2 n)) W:=
    QC.comp VC.continuousOn (fun p P0  =>  P0.2)
  have C:ContinuousOn (fun p:E × ℂ  =>  zChain (P p.1) (R p.1) p.2 n*Q p.1 (rising p.2 n)) W:=
    ((param_zChain_upper P R PC RC n).mono inter_subset_left).mul A
  have L:ContinuousOn (fun p:E × ℂ  =>  extendUpper (P p.1) (R p.1) (Q p.1) H p.2) W:=
    C.congr (fun p P0  =>  extend_at_any_height _ _ _ _ (F p.1) _ _ P0.2.2)
  exact (L.continuousAt (WO.mem_nhds qW)).continuousWithinAt

#print axioms param_zChain_upper
#print axioms param_extend_cont
end AdS5CFT4.Perturbative.QSC.MixedQ
