import AdS5CFT4.Localization.InstantonRectangleResidue
import Mathlib.Analysis.Complex.Basic
/-! # The upper-pole residue is the actual punctured complex limit
The original conditional rectangle grid is used before taking
the limit. At real distinct Cartan eigenvalues, a sufficiently
small punctured upper-pole neighbourhood avoids every shifted
grid collision. No limit of the singular individual residues
at coincident colours is asserted.
-/
noncomputable section
open Complex Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.InstantonRectangle
def correctionDen(p q v:ℂ):ℂ:=
  (v+Complex.I*(p+q-1))*(v+Complex.I*(q-1))*(v+Complex.I*(p-1))
def gridIntegrand(p q:ℕ)(v w:ℂ):ℂ:=
  rectangle v p q*rectangle w p q*
    (coeff p q+Complex.I*corr p q*(1/correctionDen p q v+1/correctionDen p q w))

theorem correction_contract(p q:ℕ)(v:ℂ)(nz:∀k:ℤ,shift v k≠0):
    edge p q v*(1/correctionDen p q v)=simple p q v:=by
  have A:edgeFactor v p q=edge p q v:=edge_factor _ _ _
  rw [←A]
  unfold edgeFactor correctionDen simple
  have E₁:shift v ((p:ℤ)-1)=v+Complex.I*((p:ℂ)-1):=by unfold shift;push_cast;rfl
  have E₂:shift v ((q:ℤ)-1)=v+Complex.I*((q:ℂ)-1):=by unfold shift;push_cast;rfl
  have E₃:shift v ((p:ℤ)+q-1)=v+Complex.I*((p:ℂ)+(q:ℂ)-1):=by unfold shift;push_cast;rfl
  have E₄:shift v (-1)=v-Complex.I:=by unfold shift;push_cast;ring
  rw [←E₁,←E₂,←E₃,←E₄]
  field_simp [nz (-1),nz ((p:ℤ)-1),nz ((q:ℤ)-1),nz ((p:ℤ)+q-1)]

theorem actual_grid_integrand(p q:ℕ)(v w:ℂ)(V:∀k:ℤ,shift v k≠0)(W:∀k:ℤ,shift w k≠0):
    gridIntegrand p q v w=upperIntegrand p q v w:=by
  unfold gridIntegrand
  rw [actual_rectangle _ V,actual_rectangle _ W,edge_factor,edge_factor]
  calc
    _=coeff p q*edge p q v*edge p q w+
      Complex.I*corr p q*(edge p q v*(1/correctionDen p q v)*edge p q w+
        edge p q v*(edge p q w*(1/correctionDen p q w))):=by ring
    _=_:=by rw [correction_contract _ _ _ V,correction_contract _ _ _ W];rfl

theorem near_upper(d:ℝ)(D:d≠0):
    ∀ᶠv:ℂ in 𝓝[≠] Complex.I,(∀k:ℤ,shift v k≠0)∧(∀k:ℤ,shift (v+d) k≠0):=by
  let ε:=min (1/2:ℝ) (|d|/2)
  have E:0 < ε:=lt_min (by norm_num) (by positivity [abs_pos.mpr D])
  have M:Metric.ball Complex.I ε∈𝓝[≠] Complex.I:=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ E)
  filter_upwards [M,self_mem_nhdsWithin] with v hv hv'
  have H:‖v-Complex.I‖<ε:=by simpa [Metric.mem_ball,dist_eq_norm] using hv
  have A:|v.im-1|<1/2:=by
    have I:=Complex.abs_im_le_norm (v-Complex.I)
    simp only [Complex.sub_im,Complex.I_im] at I
    exact I.trans_lt (H.trans_le (min_le_left ..))
  have B:|v.re| < |d| / 2 :=by
    have I:=Complex.abs_re_le_norm (v-Complex.I)
    simp only [Complex.sub_re,Complex.I_re,sub_zero] at I
    exact I.trans_lt (H.trans_le (min_le_right ..))
  constructor
  · intro k K
    have I:=congrArg Complex.im K
    simp [shift,Complex.mul_im] at I
    have U:=abs_lt.mp A
    have J:k=(-1:ℤ):=by
      by_contra N
      have S:k≤(-2:ℤ)∨0≤k:=by omega
      rcases S with S|S
      · have R:(k:ℝ)≤ -2:=by exact_mod_cast S
        linarith
      · have R:0≤(k:ℝ):=by exact_mod_cast S
        linarith
    subst k
    have Q:v=Complex.I:=by simp [shift] at K;exact sub_eq_zero.mp K
    exact hv' Q
  · intro k K
    have I:=congrArg Complex.re K
    simp [shift,Complex.mul_re] at I
    have R:v.re= -d:=by linarith
    rw [R,abs_neg] at B
    linarith [abs_pos.mpr D]

theorem numerator_continuous(p q:ℂ):
    Continuous (fun v:ℂ↦(v+Complex.I*(p-1))*(v+Complex.I*(q-1))):=by fun_prop
theorem bottom_continuous(p q:ℂ):Continuous (fun v:ℂ↦v+Complex.I*(p+q-1)):=by fun_prop
theorem upper_bottom_continuous:Continuous (fun v:ℂ↦v-Complex.I):=by fun_prop
theorem removed_CA(p q v:ℂ)(A:v+Complex.I*(p+q-1)≠0):ContinuousAt (removed p q) v:=by
  exact (numerator_continuous p q).continuousAt.div (bottom_continuous p q).continuousAt A
theorem simpleRemoved_CA(p q v:ℂ)(A:v+Complex.I*(p+q-1)≠0):
    ContinuousAt (simpleRemoved p q) v:=by
  have C:ContinuousAt (fun _:ℂ↦(1:ℂ)) v:=continuousAt_const
  have B:ContinuousAt (fun t:ℂ↦(t+Complex.I*(p+q-1))^2) v:=((bottom_continuous p q).pow 2).continuousAt
  exact C.div B (pow_ne_zero 2 A)
theorem edge_CA(p q v:ℂ)(A:v-Complex.I≠0)(B:v+Complex.I*(p+q-1)≠0):ContinuousAt (edge p q) v:=by
  exact (numerator_continuous p q).continuousAt.div
    (upper_bottom_continuous.mul (bottom_continuous p q)).continuousAt (mul_ne_zero A B)
theorem simple_CA(p q v:ℂ)(A:v-Complex.I≠0)(B:v+Complex.I*(p+q-1)≠0):ContinuousAt (simple p q) v:=by
  have C:ContinuousAt (fun _:ℂ↦(1:ℂ)) v:=continuousAt_const
  have E:ContinuousAt (fun t:ℂ↦(t-Complex.I)*(t+Complex.I*(p+q-1))^2) v:=
    (upper_bottom_continuous.mul ((bottom_continuous p q).pow 2)).continuousAt
  exact C.div E (mul_ne_zero A (pow_ne_zero 2 B))
set_option maxHeartbeats 300000 in
theorem removed_continuous(p q d:ℝ)(P:0 < p)(Q:0 < q)(D:d≠0):
    ContinuousAt (fun v:ℂ↦localRemoved p q v (v+d)) Complex.I:=by
  have A:(Complex.I+Complex.I*((p:ℂ)+q-1))≠0:=by
    rw [show Complex.I+Complex.I*((p:ℂ)+q-1)=Complex.I*((p:ℂ)+q) by ring]
    exact mul_ne_zero Complex.I_ne_zero (by exact_mod_cast (add_pos P Q).ne')
  obtain ⟨B,C,F,G⟩:=pair_den d (p+q) D
  push_cast at C
  have V:(Complex.I+(d:ℂ)-Complex.I)≠0:=by rw [show Complex.I+(d:ℂ)-Complex.I=d by ring];exact B
  have W:(Complex.I+(d:ℂ)+Complex.I*((p:ℂ)+q-1))≠0:=by
    rw [show Complex.I+(d:ℂ)+Complex.I*((p:ℂ)+q-1)=d+Complex.I*(p+q) by ring]
    exact C
  have R:=removed_CA p q Complex.I A
  have S:=simpleRemoved_CA p q Complex.I A
  have A':ContinuousAt (fun v:ℂ↦v+(d:ℂ)) Complex.I:=(continuous_id.add continuous_const).continuousAt
  have T:ContinuousAt (fun v:ℂ↦edge p q (v+d)) Complex.I:=(edge_CA p q (Complex.I+d) V W).comp (f:=fun v:ℂ↦v+(d:ℂ)) (x:=Complex.I) A'
  have U:ContinuousAt (fun v:ℂ↦simple p q (v+d)) Complex.I:=(simple_CA p q (Complex.I+d) V W).comp (f:=fun v:ℂ↦v+(d:ℂ)) (x:=Complex.I) A'
  have H₁:ContinuousAt (fun v:ℂ↦coeff p q*removed p q v*edge p q (v+d)) Complex.I:=
    (R.const_mul (coeff p q)).mul T
  have H₂:ContinuousAt (fun v:ℂ↦simpleRemoved p q v*edge p q (v+d)+removed p q v*simple p q (v+d)) Complex.I:=
    (S.mul T).add (R.mul U)
  exact H₁.add (H₂.const_mul (Complex.I*corr p q))

theorem original_cancel_eventually(p q:ℕ)(d:ℝ)(D:d≠0):
    (fun v:ℂ↦(v-Complex.I)*gridIntegrand p q v (v+d))=ᶠ[𝓝[≠] Complex.I]
      (fun v:ℂ↦localRemoved p q v (v+d)):=by
  filter_upwards [near_upper d D,self_mem_nhdsWithin] with v hv h
  have V:v≠Complex.I:=h
  change (v-Complex.I)*gridIntegrand p q v (v+d)=localRemoved p q v (v+d)
  rw [actual_grid_integrand p q v (v+d) hv.1 hv.2,actual_local_cancel _ _ _ _ V]

#print axioms near_upper
#print axioms removed_continuous
#print axioms original_cancel_eventually
end AdS5CFT4.Localization.InstantonRectangle
