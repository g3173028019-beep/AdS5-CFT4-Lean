import AdS5CFT4.SUSY.SixImpurityEigenvectorBranch
import AdS5CFT4.SUSY.SixImpurityMeasuredPair
/-! Selected actual finite-rank weak-coupling bridge:
the real local eigenbranch of the TWO-LOOP TRUNCATED physical
operator is a nonzero measured SU trace polynomial. Its
derivative equals the true free-Gaussian diagonal matrix
element of the normalized D4, and also the independently
computed characteristic-polynomial slope. The exact source
BKS action on its literal commutator basis remains explicit.
No assertion of an all-loop/nonperturbative branch. -/
noncomputable section
namespace AdS5CFT4.SUSY.SixImpurity
open Matrix Filter
open scoped BigOperators Topology
open AdS5CFT4.Protected.Gaussian (inner)

def castVec (v:Fin 3→ℝ):Fin 3→ℂ:=fun i=>(v i:ℂ)
lemma castVec_injective : Function.Injective castVec:=by
  intro a b E
  funext i
  exact Complex.ofReal_injective (congrFun E i)
lemma castVec_zero:castVec 0=0:=by funext i;simp [castVec]
lemma castVec_cont : Continuous castVec:=by
  unfold castVec;fun_prop
lemma pencil_cast (n t:ℝ)(i j:Fin 3):
    pencil (n:ℂ) (t:ℂ) i j=(↑(pencil n t i j):ℂ):=by
  fin_cases i <;>fin_cases j <;>simp [pencil,D2Mat,D4Mat] <;>push_cast <;>ring
lemma cast_eigen {n t x:ℝ}{v:Fin 3→ℝ}(H:pencil n t *ᵥ v=x • v):
    pencil (n:ℂ) (t:ℂ)*ᵥ castVec v=(x:ℂ) • castVec v:=by
  funext i
  have E:=congrArg Complex.ofReal (congrFun H i)
  simp only [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul] at E
  simpa only [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,pencil_cast,castVec] using E

lemma fixed_left_tendsto {A B C:Type*}[TopologicalSpace A][TopologicalSpace B][TopologicalSpace C]
    (g:A→B→C)(G:Continuous (fun q:A×B=>g q.1 q.2))(a:A)
    (v:ℝ→B)(b:B)(H:Tendsto v (𝓝 (0:ℝ)) (𝓝 b)):
    Tendsto (fun t=>g a (v t)) (𝓝 (0:ℝ)) (𝓝 (g a b)):=
  G.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds H)
lemma map_param_tendsto {A B:Type*}[TopologicalSpace A][TopologicalSpace B]
    (g:A→B)(G:Continuous g)(v:ℝ→A)(a:A)(H:Tendsto v (𝓝 (0:ℝ)) (𝓝 a)):
    Tendsto (fun t=>g (v t)) (𝓝 (0:ℝ)) (𝓝 (g a)):=
  G.continuousAt.tendsto.comp H

theorem measured_FH {N:ℕ}(H:BKSRead N)(x d:ℝ)(f:ℝ→ℝ)(f0:f 0=x)(D:HasDerivAt f d 0)
    (v:ℝ→Fin 3→ℂ)(V:Tendsto v (𝓝 0) (𝓝 (v 0)))(NZ:pairing N (v 0) (v 0)≠0)
    (E0:pencil (N:ℂ) 0 *ᵥ v 0=(x:ℂ) • v 0)
    (E:∀ᶠ (t:ℝ) in 𝓝 (0:ℝ),pencil (N:ℂ) (t:ℂ)*ᵥ v t=(f t:ℂ) • v t):
    (d:ℂ)=pairing N (v 0) (scaled4Vec N (v 0))/pairing N (v 0) (v 0):=by
  have den:Tendsto (fun t=>pairing N (v 0) (v t)) (𝓝 0) (𝓝 (pairing N (v 0) (v 0))):=
    fixed_left_tendsto (pairing N) (pairing_continuous N) (v 0) v (v 0) V
  have num:Tendsto (fun t=>pairing N (v 0) (scaled4Vec N (v t))) (𝓝 0)
      (𝓝 (pairing N (v 0) (scaled4Vec N (v 0)))):=
    fixed_left_tendsto (pairing N) (pairing_continuous N) (v 0) _ _ (map_param_tendsto (scaled4Vec N) (scaled4Vec_cont N) v (v 0) V)
  have ratio:=num.div den NZ
  have sl:=hasDerivAt_iff_tendsto_slope.mp D
  rw [slope_fun_def_field,f0] at sl
  simp only [sub_zero] at sl
  have cs:Tendsto (fun t=>((f t-x)/t:ℝ)) (𝓝[≠] (0:ℝ)) (𝓝 d):=sl
  have L:=Complex.continuous_ofReal.continuousAt.tendsto.comp cs
  apply tendsto_nhds_unique L ((ratio.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [E.filter_mono nhdsWithin_le_nhds,(den.eventually_ne NZ).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht htD ht0
  have Q:=exact_measured_difference H x (f t) t (v 0) (v t) E0 ht
  have TN:(t:ℂ)≠0:=by exact_mod_cast (show t≠0 from ht0)
  change pairing N (v 0) (scaled4Vec N (v t))/pairing N (v 0) (v t)=((↑((f t-x)/t)):ℂ)
  push_cast
  field_simp [TN,htD]
  linear_combination -Q

theorem actual_two_loop_spectral_bridge {N:ℕ}(h:4≤N)(H:BKSRead N)(x:ℝ)(E:p0 (N:ℝ) x=0):
    ∃(f:ℝ→ℝ)(v:ℝ→Fin 3→ℂ),
      f 0=x ∧ HasDerivAt f (-p1 (N:ℝ) x/prime0 (N:ℝ) x) 0 ∧
      (∀ᶠ (t:ℝ) in 𝓝 (0:ℝ),actualState N (v t)≠0 ∧
        physicalPencil (t:ℂ) (actualState N (v t))=(f t:ℂ) • actualState N (v t)) ∧
      actualState N (v 0)≠0 ∧
      ((-p1 (N:ℝ) x/prime0 (N:ℝ) x:ℝ):ℂ)=
      pairing N (v 0) (scaled4Vec N (v 0))/pairing N (v 0) (v 0):=by
  have hn:4≤(N:ℝ):=by exact_mod_cast h
  obtain ⟨f,f0,D,R⟩:=selected_real_branch hn E
  have C:Tendsto f (𝓝 0) (𝓝 x):=by simpa [f0] using D.continuousAt.tendsto
  obtain ⟨V0,Vc,VE⟩:=selected_vec_branch hn E f f0 C R
  let v:=fun t=>castVec (eigvec (N:ℝ) t (f t))
  have NZ0:v 0≠0:=by
    intro T
    apply V0
    exact castVec_injective (by simpa [v,castVec_zero] using T)
  have Cv:Tendsto v (𝓝 0) (𝓝 (v 0)):=map_param_tendsto castVec castVec_cont _ _ Vc
  have E0:pencil (N:ℂ) 0 *ᵥ v 0=(x:ℂ) • v 0:=by
    have T:char (N:ℝ) 0 x=0:=by simp [exact_characteristic (by linarith: (N:ℝ)≠0),E]
    rw [show v 0=castVec (eigvec (N:ℝ) 0 x) by simp [v,f0]]
    simpa using cast_eigen (cross_eigen (N:ℝ) 0 x T)
  have EV:∀ᶠ (t:ℝ) in 𝓝 (0:ℝ),v t≠0 ∧ pencil (N:ℂ) (t:ℂ)*ᵥ v t=(f t:ℂ) • v t:=by
    filter_upwards [VE] with t ht
    refine ⟨fun T=>ht.1 (castVec_injective (by simpa [v,castVec_zero] using T)),cast_eigen ht.2⟩
  have M:pairing N (v 0) (v 0)≠0:=measured_state_nonzero h _ NZ0
  refine ⟨f,v,f0,D,?_,physical_state_nonzero h _ NZ0,measured_FH H x _ f f0 D v Cv M E0 (EV.mono fun t ht=>ht.2)⟩
  filter_upwards [EV] with t ht
  exact ⟨physical_state_nonzero h _ ht.1,by rw [physical_pencil_read H,ht.2,actualState_smul]⟩
#print axioms measured_FH
#print axioms actual_two_loop_spectral_bridge
end AdS5CFT4.SUSY.SixImpurity
