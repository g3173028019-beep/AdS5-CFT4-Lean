import AdS5CFT4.Protected.TenGreenZonalProjector
import AdS5CFT4.SUSY.PolarizationSpan

/-! Reconcile the actual measured Fischer *polynomial* harmonic space
with the full complex-null *covariant source* span. This converts the
already checked algebraic vanishing-ideal theorem to a measured
linear source map, without assuming null powers independently span. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Packet
open MvPolynomial Finset RoundFive KK.Polarization MixedExchange RoundFive.GeneralMoment
open AdS5CFT4.Perturbative.BargmannTransport
open AdS5CFT4.SUSY.Polarized (atSource nullSpan nullSpan_eq_traceless)
open scoped Classical ComplexConjugate
abbrev Null:= {v:Six // scalar v v=0}

def pure(j:ℕ)(v:Null):Shell j:=⟨lin v.val^j,by simpa using (lin_hom v.val).pow j⟩
def powers(j:ℕ):Submodule ℂ (Shell j):=Submodule.span ℂ (Set.range (pure j))

lemma conj_involution(F:P):conjPoly (conjPoly F)=F:=by ext d;simp [conjPoly,coeff_map]
lemma conj_lin(v:Six):conjPoly (lin v)=lin (bar v):=by unfold conjPoly lin;simp [map_sum,map_mul,bar]

def fischerDual(j:ℕ):Shell j→ₗ[ℂ]Module.Dual ℂ (Shell j) where
 toFun F:={toFun:=fun G=>Gaussian.inner (conjPoly F.val) G.val
           map_add':=by intro G H;change Gaussian.inner _ (G.val+H.val)=_;rw [Perturbative.BargmannTransport.inner_add_right]
           map_smul':=by intro c G;change Gaussian.inner _ (c • G.val)=_;rw [smul_eq_C_mul,scale_right];rfl}
 map_add' F H:=by
  ext G;change Gaussian.inner (conjPoly (F.val+H.val)) G.val=Gaussian.inner (conjPoly F.val) G.val+Gaussian.inner (conjPoly H.val) G.val
  rw [map_add,Perturbative.BargmannTransport.inner_add_left]
 map_smul' c F:=by
  ext G;change Gaussian.inner (conjPoly (c • F.val)) G.val=c*Gaussian.inner (conjPoly F.val) G.val
  rw [smul_eq_C_mul,map_mul,show conjPoly (C c)=C (conj c) by simp [conjPoly],scale_left,starRingEnd_self_apply]

lemma fischerDual_apply(j:ℕ)(F G:Shell j):fischerDual j F G=Gaussian.inner (conjPoly F.val) G.val:=rfl

lemma dual_injective(j:ℕ):Function.Injective (fischerDual j):=by
 apply (LinearMap.ker_eq_bot).mp
 rw [Submodule.eq_bot_iff]
 intro F HF
 have HF':fischerDual j F=0:=LinearMap.mem_ker.mp HF
 let G:Shell j:=⟨conjPoly F.val,conj_hom F.val j F.property⟩
 have H:=congrArg (fun f:Module.Dual ℂ (Shell j)=>f G) HF'
 change Gaussian.inner (conjPoly F.val) (conjPoly F.val)=0 at H
 have E:=congrArg conjPoly ((Gaussian.inner_self_zero_iff _).mp H)
 rw [conj_involution,map_zero] at E
 exact Subtype.ext E

lemma dual_pure(j:ℕ)(v:Null):fischerDual j (pure j v)=(j.factorial:ℂ) • atSource j v.val:=by
 ext G
 change Gaussian.inner (conjPoly (lin v.val^j)) G.val=(j.factorial:ℂ)*eval v.val G.val
 rw [map_pow,conj_lin,reproduce _ _ _ G.property]

lemma source_map_contains(j:ℕ):nullSpan j≤Submodule.map (fischerDual j) (powers j):=by
 apply Submodule.span_le.mpr
 rintro _ ⟨v,rfl⟩
 have K:(j.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero j
 refine ⟨(j.factorial:ℂ)⁻¹ • pure j ⟨v.val,v.property⟩,(powers j).smul_mem _ (Submodule.subset_span ⟨_,rfl⟩),?_⟩
 rw [map_smul,dual_pure,smul_smul,inv_mul_cancel₀ K,one_smul]

set_option maxHeartbeats 500000 in
theorem actual_null_span(k:ℕ):powers (k+2)=S5Spectral.Harmonic k:=by
 apply le_antisymm
 · apply Submodule.span_le.mpr
   rintro _ ⟨v,rfl⟩
   change S5Spectral.homogeneousLap k (pure (k+2) v)=0
   apply Subtype.ext;exact linpow_lap _ _ v.property
 · intro F hF
   have Q:lap F.val=0:=congrArg Subtype.val (show S5Spectral.homogeneousLap k F=0 from hF)
   have H:fischerDual (k+2) F∈tracelessTensors k:=by
    rw [traceless_tensor_iff]
    intro G
    rw [fischerDual_apply]
    change Gaussian.inner (conjPoly F.val) (G.val*radiusSq)=0
    rw [mul_comm G.val radiusSq]
    rw [←inner_conj,lap_adj,conj_lap,Q,map_zero]
    simp [Gaussian.inner_coeff]
   have M:fischerDual (k+2) F∈Submodule.map (fischerDual (k+2)) (powers (k+2)):=source_map_contains _ (by rw [nullSpan_eq_traceless];exact H)
   obtain ⟨G,hG,E⟩:=Submodule.mem_map.mp M
   have Eq:G=F:=dual_injective (k+2) E
   rw [←Eq];exact hG

#print axioms actual_null_span
end AdS5CFT4.Protected.S5Packet
