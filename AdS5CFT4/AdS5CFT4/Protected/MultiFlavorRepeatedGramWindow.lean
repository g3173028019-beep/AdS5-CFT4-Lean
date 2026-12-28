import AdS5CFT4.Protected.MultiFlavorRepeatedGramBound
import AdS5CFT4.Protected.MultiFlavorRepeatedMeasuredBinding
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Exp
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset Filter Real
open scoped Classical Topology
variable {F:Type*}[Fintype F] {n:ℕ}
lemma actual_row_product{N n:ℕ}(hN:0<N):rowRatio N n=∏i∈range n,(1+(i:ℝ)/(N:ℝ)):=by
 unfold rowRatio
 rw [Nat.ascFactorial_eq_prod_range,Nat.cast_prod,show (N:ℝ)^n=∏i∈range n,(N:ℝ) by simp,←Finset.prod_div_distrib]
 apply prod_congr rfl;intro i _
 rw [Nat.cast_add,add_div,div_self (by exact_mod_cast hN.ne')]
lemma row_atLeast_one{N n:ℕ}(hN:0<N):1≤rowRatio N n:=by
 rw [actual_row_product hN]
 exact Finset.one_le_prod₀ (fun i _=>le_add_of_nonneg_right (by positivity))
lemma range_linear(n:ℕ):(∑i∈range n,(i:ℝ))=(n:ℝ)*((n:ℝ)-1)/2:=by
 induction n with
 |zero=>simp
 |succ n ih=>rw [sum_range_succ,ih,Nat.cast_succ];ring
theorem actual_row_exp{N n:ℕ}(hN:0<N):rowRatio N n≤Real.exp ((n:ℝ)*((n:ℝ)-1)/(2*(N:ℝ))):=by
 rw [actual_row_product hN]
 calc _≤∏i∈range n,Real.exp ((i:ℝ)/(N:ℝ)):=by
        apply Finset.prod_le_prod₀
        · intro i _;positivity
        · intro i _;simpa only [add_comm] using Real.add_one_le_exp ((i:ℝ)/(N:ℝ))
      _=_:=by rw [←Real.exp_sum,←sum_div,range_linear];congr 1;ring
def physicalRatio(N:ℕ)(f:Fin n→F)(v:P n→ℂ):ℂ:=Gaussian.inner (literalPacket N f v) (literalPacket N f v)/((N:ℂ)^n*(planarOrbitSq f v:ℂ))
theorem actual_relative_error{N:ℕ}(hN:0<N)(f:Fin n→F)(v:P n→ℂ)(hp:0<planarOrbitSq f v):‖physicalRatio N f v-1‖≤rowRatio N n-1:=by
 have hn:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 have hv:(planarOrbitSq f v:ℂ)≠0:=by exact_mod_cast hp.ne'
 unfold physicalRatio
 rw [show Gaussian.inner (literalPacket N f v) (literalPacket N f v)/((N:ℂ)^n*(planarOrbitSq f v:ℂ))-1=(Gaussian.inner (literalPacket N f v) (literalPacket N f v)/(N:ℂ)^n-(planarOrbitSq f v:ℂ))/(planarOrbitSq f v:ℂ) by field_simp [pow_ne_zero _ hn,hv] <;> ring,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
 exact (div_le_iff₀ hp).mpr (actual_uniform_gram hN f (actual_repeated_Sewasured N f) v)
theorem ratio_window(J:ℕ→ℕ)(small:Tendsto (fun N:ℕ=>(J N:ℝ)^2/(N:ℝ)) atTop (𝓝 0)):Tendsto (fun N=>rowRatio N (J N)) atTop (𝓝 1):=by
 have A:Tendsto (fun N:ℕ=>((J N:ℝ)^2/(N:ℝ))/2) atTop (𝓝 0):=by simpa using small.div_const (2:ℝ)
 have B:Tendsto (fun N:ℕ=>Real.exp (((J N:ℝ)^2/(N:ℝ))/2)) atTop (𝓝 1):=by simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp A
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds B
 · filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
   exact row_atLeast_one (by omega)
 · filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
   have h:(0:ℝ)<N:=by exact_mod_cast (show 0<N by omega)
   apply (actual_row_exp (n:=J N) (N:=N) (by omega)).trans
   apply Real.exp_le_exp.mpr
   rw [show (J N:ℝ)^2/(N:ℝ)/2=(J N:ℝ)^2/(2*(N:ℝ)) by ring]
   apply div_le_div_of_nonneg_right _ (by positivity)
   nlinarith [show (0:ℝ)≤J N by positivity]
theorem actual_moving_repeated_window(J:ℕ→ℕ)(f:(N:ℕ)→Fin (J N)→F)(v:(N:ℕ)→P (J N)→ℂ)(domain:∀ᶠ N:ℕ in atTop,0<planarOrbitSq (f N) (v N))(small:Tendsto (fun N:ℕ=>(J N:ℝ)^2/(N:ℝ)) atTop (𝓝 0)):Tendsto (fun N=>physicalRatio N (f N) (v N)) atTop (𝓝 1):=by
 have T:=ratio_window J small
 have U:Tendsto (fun N=>rowRatio N (J N)-1) atTop (𝓝 0):=by simpa using T.sub_const (1:ℝ)
 apply tendsto_iff_norm_sub_tendsto_zero.2
 refine squeeze_zero' (Eventually.of_forall (fun N=>norm_nonneg _)) ?_ U
 filter_upwards [eventually_ge_atTop (1:ℕ),domain] with N hN hp
 exact actual_relative_error (by omega) (f N) (v N) hp
#print axioms actual_row_exp
#print axioms actual_relative_error
#print axioms actual_moving_repeated_window
end AdS5CFT4.Protected.MultiFlavorJM
