import AdS5CFT4.Localization.TorusD1DBI
/-! # Two genuine T-duality radius/kinetic normalizations
For a rectangular spatial torus of physical lengths L₂,L₃, the
supplied string T-duality rules are Lᵢ'=(2π)^2 α'/Lᵢ and
g_s'=g_s (2π)^2 α'/(L₂L₃), plus the D3 open-string normalization
e_4²=2πg_s in charge-one convention. The D1 transverse positions
are X'_i=L'_i φ_i/(2π), X^I=2πα' Φ^I. Match all eight real kinetic
directions via the actual independent D1 determinant limit.
No interacting 2d matrix-string or quantum winding equivalence. -/
open Real Finset Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.TorusReduction

def dualLength(L α:ℝ):ℝ:=4*π^2*α/L
def dualCoupling(gs L M α:ℝ):ℝ:=gs*4*π^2*α/(L*M)
def wilsonScale(L α:ℝ):ℝ:=dualLength L α/(2*π)
def scalarScale(α:ℝ):ℝ:=2*π*α
def embedD1(L M α:ℝ)(u:V2)(w:Fin 6→ℝ):Fin 2 ⊕ Fin 6→ℝ
  | Sum.inl i=>wilsonScale (if i=0 then L else M) α*u i
  | Sum.inr j=>scalarScale α*w j

theorem double_length(L α:ℝ)(H:0<L)(A:0<α):dualLength (dualLength L α) α=L:=by
  unfold dualLength
  field_simp [H.ne',A.ne',Real.pi_ne_zero]

theorem double_coupling(gs L M α:ℝ)(H:0<L)(K:0<M)(A:0<α):
    dualCoupling (dualCoupling gs L M α) (dualLength L α) (dualLength M α) α=gs:=by
  unfold dualCoupling dualLength
  field_simp [H.ne',K.ne',A.ne',Real.pi_ne_zero]
  <;>ring

theorem embed_norm(L M α:ℝ)(u:V2)(w:Fin 6→ℝ):
    transverseSq (embedD1 L M α u w)=
      (wilsonScale L α)^2*(u 0)^2+(wilsonScale M α)^2*(u 1)^2+
        (scalarScale α)^2*∑j:Fin 6,(w j)^2:=by
  unfold transverseSq
  rw [Fintype.sum_sum_type,Fin.sum_univ_two]
  simp only [embedD1,if_true,if_pos rfl,show (1:Fin 2)≠0 by decide,if_false,mul_pow,←mul_sum]

theorem wilson_kinetic_coeff(gs L M α:ℝ)(G:0<gs)(H:0<L)(K:0<M)(A:0<α):
    d1Tension (dualCoupling gs L M α) α/2*(wilsonScale L α)^2=M/(4*π*gs*L) ∧
    d1Tension (dualCoupling gs L M α) α/2*(wilsonScale M α)^2=L/(4*π*gs*M) ∧
    d1Tension (dualCoupling gs L M α) α/2*(scalarScale α)^2=L*M/(4*π*gs):=by
  unfold d1Tension dualCoupling wilsonScale scalarScale dualLength
  refine ⟨?_,?_,?_⟩ <;>
    field_simp [G.ne',H.ne',K.ne',A.ne',Real.pi_ne_zero] <;> ring

def scalarTime(w:Fin 6→V2):Fin 6→ℝ:=fun i↦w i 0
def scalarSpace(w:Fin 6→V2):Fin 6→ℝ:=fun i↦w i 1

theorem actual_D1_match(gs L M α:ℝ)(G:0<gs)(H:0<L)(K:0<M)(A:0<α)(u v:V2)(w:Fin 6→V2):
    Tendsto (fun ε:ℝ↦d1Excess (dualCoupling gs L M α) α
      (embedD1 L M α u (scalarTime w)) (embedD1 L M α v (scalarSpace w)) ε/ε^2)
      (𝓝[≠] 0)
      (𝓝 (torusIntegral (L^2) 0 (M^2) (L*M) (2*π*gs) 0 0 u v w)):=by
  have S:=actual_D1_kinetic (dualCoupling gs L M α) α (embedD1 L M α u (scalarTime w))
    (embedD1 L M α v (scalarSpace w))
  have C:=wilson_kinetic_coeff gs L M α G H K A
  rw [actual_zero_mode_action _ _ _ _ _ _ _ (mul_pos H K) (by positivity),targetLag,tauY,tauX] 
  convert S using 1
  rw [embed_norm,embed_norm]
  simp only [scalarTime,scalarSpace,quad,sum_add_distrib,sum_neg_distrib,pow_zero,zero_pow (by norm_num:2≠0),
    zero_mul,mul_zero,zero_div,zero_sub,neg_zero]
  have Z:d1Tension (dualCoupling gs L M α) α/2*
      ((wilsonScale L α)^2*u 0^2+(wilsonScale M α)^2*u 1^2+
       (scalarScale α)^2*∑j:Fin 6,(w j 0)^2-
       ((wilsonScale L α)^2*v 0^2+(wilsonScale M α)^2*v 1^2+
       (scalarScale α)^2*∑j:Fin 6,(w j 1)^2))=
      (d1Tension (dualCoupling gs L M α) α/2*(wilsonScale L α)^2)*(u 0^2-v 0^2)+
      (d1Tension (dualCoupling gs L M α) α/2*(wilsonScale M α)^2)*(u 1^2-v 1^2)+
      (d1Tension (dualCoupling gs L M α) α/2*(scalarScale α)^2)*
       ((∑j:Fin 6,(w j 0)^2)-(∑j:Fin 6,(w j 1)^2)):=by ring
  rw [Z,C.1,C.2.1,C.2.2]
  field_simp [G.ne',H.ne',K.ne',Real.pi_ne_zero] <;> ring

#print axioms wilson_kinetic_coeff
#print axioms actual_D1_match
end AdS5CFT4.Localization.TorusReduction
