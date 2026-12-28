import AdS5CFT4.SUSY.N1TrialRCharges
import Mathlib.Analysis.Calculus.LocalExtr.Basic
/-! Actual finite-colour N=4 trial a polynomial under its
N=1 cubic superpotential constraint. Intriligator–Wecht
hep-th/0304128 a-max Ward theorem remains physics input.
The selected allowed mixing plane, its true derivatives,
maximum and uniqueness are independent new content. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.N1Trial
open Real Filter Set
open scoped Topology
def fac(d:ℕ):ℝ:=(27/32:ℝ)*(d:ℝ)
def third(x y:ℝ):ℝ:=2-x-y
theorem trial_gap(d:ℕ)(x y:ℝ):
 trialA d (2/3) (2/3)-trialA d x y=
 fac d*((third x y)*(x-y)^2/4+(8-3*third x y)*(3*third x y-2)^2/108):=by
 rw [actual_trial_poly,actual_trial_poly]
 unfold fac third
 ring
lemma fac_pos{d:ℕ}(h:0<d):0<fac d:=by unfold fac;positivity
theorem simplex_max(d:ℕ)(x y:ℝ)(hx:0≤x)(hy:0≤y)(hz:0≤third x y):
 trialA d x y≤trialA d (2/3) (2/3):=by
 have h3:0≤8-3*third x y:=by unfold third;linarith
 apply sub_nonneg.mp
 rw [trial_gap]
 unfold fac
 positivity
theorem simplex_unique{d:ℕ}(hd:0<d)(x y:ℝ)(hx:0≤x)(hy:0≤y)(hz:0≤third x y)
 (E:trialA d x y=trialA d (2/3) (2/3)):x=2/3∧y=2/3:=by
 have h3:0<8-3*third x y:=by unfold third;linarith
 have Q:=trial_gap d x y
 rw [E,sub_self,eq_comm,mul_eq_zero] at Q
 have H:=Q.resolve_left (fac_pos hd).ne'
 have a:0≤third x y*(x-y)^2/4:=by positivity
 have b:0≤(8-3*third x y)*(3*third x y-2)^2/108:=by positivity
 have U:third x y*(x-y)^2/4=0:=by linarith
 have V:(8-3*third x y)*(3*third x y-2)^2/108=0:=by linarith
 have K:(3*third x y-2)^2=0:=(mul_eq_zero.mp ((div_eq_zero_iff.mp V).resolve_right (by norm_num))).resolve_left h3.ne'
 have C:third x y=2/3:=by have H:=sq_eq_zero_iff.mp K;linarith
 have L:(x-y)^2=0:=(mul_eq_zero.mp ((div_eq_zero_iff.mp U).resolve_right (by norm_num))).resolve_left (by rw [C];norm_num)
 have XY:=sq_eq_zero_iff.mp L
 unfold third at C
 exact ⟨by linarith,by linarith⟩
theorem actual_dx(d:ℕ)(x y:ℝ):
 HasDerivAt (fun t=>trialA d t y) (fac d*y*(2-2*x-y)) x:=by
 simp_rw [actual_trial_poly]
 change HasDerivAt _ _ _
 have E:=((hasDerivAt_id' x).mul_const (fac d*y)).mul
   (((hasDerivAt_const x (2-y)).sub (hasDerivAt_id' x)))
 convert E using 1
 · funext t; simp only [Pi.mul_apply,Pi.sub_apply]; unfold fac; ring
 · simp only [Pi.sub_apply]; unfold fac; ring
theorem actual_dy(d:ℕ)(x y:ℝ):
 HasDerivAt (fun t=>trialA d x t) (fac d*x*(2-x-2*y)) y:=by
 simp_rw [actual_trial_poly]
 change HasDerivAt _ _ _
 have E:=((hasDerivAt_id' y).mul_const (fac d*x)).mul
   (((hasDerivAt_const y (2-x)).sub (hasDerivAt_id' y)))
 convert E using 1
 · funext t; simp only [Pi.mul_apply,Pi.sub_apply]; unfold fac; ring
 · simp only [Pi.sub_apply]; unfold fac; ring
theorem critical_set{d:ℕ}(hd:0<d)(x y:ℝ)
 (a:fac d*y*(2-2*x-y)=0)(b:fac d*x*(2-x-2*y)=0):
 (x=2/3∧y=2/3)∨(x=0∧y=0)∨(x=2∧y=0)∨(x=0∧y=2):=by
 have A: y=0∨2-2*x-y=0:=by
  rcases mul_eq_zero.mp a with h|h
  · exact Or.inl ((mul_eq_zero.mp h).resolve_left (fac_pos hd).ne')
  · exact Or.inr h
 have B: x=0∨2-x-2*y=0:=by
  rcases mul_eq_zero.mp b with h|h
  · exact Or.inl ((mul_eq_zero.mp h).resolve_left (fac_pos hd).ne')
  · exact Or.inr h
 rcases A with A|A <;>rcases B with B|B
 · exact Or.inr (Or.inl ⟨B,A⟩)
 · exact Or.inr (Or.inr (Or.inl ⟨by linarith,A⟩))
 · exact Or.inr (Or.inr (Or.inr ⟨B,by linarith⟩))
 · exact Or.inl ⟨by linarith,by linarith⟩
def trialPair(d:ℕ)(p:ℝ×ℝ):ℝ:=trialA d p.1 p.2
theorem actual_local_max(d:ℕ):IsLocalMax (trialPair d) ((2/3:ℝ),(2/3:ℝ)):=by
 change ∀ᶠ p in 𝓝 ((2/3:ℝ),(2/3:ℝ)),trialPair d p≤trialPair d (2/3,2/3)
 have X:∀ᶠ p:ℝ×ℝ in 𝓝 ((2/3:ℝ),(2/3:ℝ)),0<p.1:=
  continuous_fst.continuousAt.tendsto.eventually (Ioi_mem_nhds (by norm_num))
 have Y:∀ᶠ p:ℝ×ℝ in 𝓝 ((2/3:ℝ),(2/3:ℝ)),0<p.2:=
  continuous_snd.continuousAt.tendsto.eventually (Ioi_mem_nhds (by norm_num))
 have C:Continuous (fun p:ℝ×ℝ=>third p.1 p.2):=by unfold third;fun_prop
 have Z:∀ᶠ p:ℝ×ℝ in 𝓝 ((2/3:ℝ),(2/3:ℝ)),0<third p.1 p.2:=
  C.continuousAt.tendsto.eventually (Ioi_mem_nhds (by unfold third;norm_num))
 filter_upwards [X,Y,Z] with p hp hq hr
 exact simplex_max d p.1 p.2 hp.le hq.le hr.le
lemma no_vertex{d:ℕ}(hd:0<d)(p:ℝ×ℝ)(c:ℝ→ℝ×ℝ)(C:Continuous c)(z:c 0=p)
 (rise:∀t:ℝ,0<t→t<1→trialPair d p<trialPair d (c t)):¬IsLocalMax (trialPair d) p:=by
 intro H
 change ∀ᶠ q in 𝓝 p,trialPair d q≤trialPair d p at H
 have F:Tendsto c (𝓝 (0:ℝ)) (𝓝 p):=by simpa [z] using (C.continuousAt (x:=0)).tendsto
 have G:∀ᶠ t in 𝓝[>] (0:ℝ),trialPair d (c t)≤trialPair d p:=(F.eventually H).filter_mono nhdsWithin_le_nhds
 have I:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo (0:ℝ) 1:=Ioo_mem_nhdsGT (by norm_num)
 have B:∀ᶠ t in 𝓝[>] (0:ℝ),False:=by
  filter_upwards [G,I] with t ht hi
  exact (not_lt_of_ge ht) (rise t hi.1 hi.2)
 exact B.exists.elim (fun _ h=>h)
theorem actual_unique_local_max{d:ℕ}(hd:0<d)(p:ℝ×ℝ)
 (H:IsLocalMax (trialPair d) p):p=(2/3,2/3):=by
 rcases p with ⟨x,y⟩
 have H0:∀ᶠ q in 𝓝 (x,y),trialPair d q≤trialPair d (x,y):=H
 have E:Tendsto (fun t:ℝ=>(t,y)) (𝓝 x) (𝓝 (x,y)):=(show Continuous (fun t:ℝ=>(t,y)) by fun_prop).continuousAt.tendsto
 have F:Tendsto (fun t:ℝ=>(x,t)) (𝓝 y) (𝓝 (x,y)):=(show Continuous (fun t:ℝ=>(x,t)) by fun_prop).continuousAt.tendsto
 have Hx:IsLocalMax (fun t=>trialA d t y) x:=E.eventually H0
 have Hy:IsLocalMax (fun t=>trialA d x t) y:=F.eventually H0
 rcases critical_set hd x y (Hx.hasDerivAt_eq_zero (actual_dx d x y)) (Hy.hasDerivAt_eq_zero (actual_dy d x y)) with E|E
 · exact Prod.ext E.1 E.2
 · exfalso
   rcases E with E|E|E <;>rcases E with ⟨rfl,rfl⟩
   · apply no_vertex hd (0,0) (fun t=>(t,t)) (by fun_prop) rfl _ H
     intro t hp ht
     unfold trialPair
     rw [actual_trial_poly,actual_trial_poly]
     simp only [mul_zero,zero_mul]
     have a:0<2-t-t:=by linarith
     positivity
   · apply no_vertex hd (2,0) (fun t=>(2-2*t,t)) (by fun_prop) (by simp) _ H
     intro t hp ht
     unfold trialPair
     rw [actual_trial_poly,actual_trial_poly]
     simp only [mul_zero,zero_mul]
     have a:0<2-2*t:=by linarith
     have b:0<2-(2-2*t)-t:=by linarith
     positivity
   · apply no_vertex hd (0,2) (fun t=>(t,2-2*t)) (by fun_prop) (by simp) _ H
     intro t hp ht
     unfold trialPair
     rw [actual_trial_poly,actual_trial_poly]
     simp only [mul_zero,zero_mul]
     have a:0<2-2*t:=by linarith
     have b:0<2-t-(2-2*t):=by linarith
     positivity
#print axioms simplex_unique
#print axioms actual_local_max
#print axioms actual_unique_local_max
end AdS5CFT4.SUSY.Singleton.N1Trial
