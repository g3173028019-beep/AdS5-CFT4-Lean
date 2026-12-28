import AdS5CFT4.Moduli.SphereChargedSpecies
import Mathlib.Analysis.Normed.Group.Tannery
/-! Charged free large-N thermal Haar saddle in the positive
grand-energy domain. The first winding has a unique crossing
and all later winding costs are positive at this crossing.
This is distinct from the finite-N Bose divergence at
|μ_R|L=1 and from strong-coupling charged black holes. -/
noncomputable section
namespace AdS5CFT4.Moduli.ChargedLetters
open Real Set Filter Finset
open scoped Topology

theorem speciesTrace_nonneg(b χ:ℝ)(j:ℕ):0 ≤ speciesTrace b χ j:=by
  unfold speciesTrace fug
  exact Finset.sum_nonneg (fun i _=>mul_nonneg (deg_pos j i).le (exp_pos _).le)

theorem speciesTrace_strict{b c χ:ℝ}(H:|χ|<1)(bc:b<c)(j:ℕ):
    speciesTrace c χ j<speciesTrace b χ j:=by
  have D(i:Fin 6):deg j i*fug c χ j i<deg j i*fug b χ j i:=by
    apply mul_lt_mul_of_pos_left _ (deg_pos j i)
    unfold fug
    apply exp_lt_exp.mpr
    nlinarith only [mul_pos (sub_pos.mpr bc) (gap_pos H j i)]
  unfold speciesTrace
  apply Finset.sum_lt_sum (fun i _=>(D i).le)
  exact ⟨0,mem_univ _,D 0⟩

theorem total_strictAnti{χ:ℝ}(H:|χ|<1):StrictAntiOn (fun b=>total b χ) (Ioi (0:ℝ)):=by
  intro b hb c hc bc
  have B:=actual_species_sum (show 0 < b from hb) (χ:=χ)
  have C:=actual_species_sum (show 0 < c from hc) (χ:=χ)
  change total c χ<total b χ
  rw [←B.tsum_eq,←C.tsum_eq]
  apply Summable.tsum_lt_tsum (i:=0) (fun j=>(speciesTrace_strict H bc j).le) _
      C.summable B.summable
  exact speciesTrace_strict H bc 0

def totalFormula(b χ:ℝ):ℝ:=
    weight2 (b*χ)*scalarTrace (exp (-b))+vectorTrace (exp (-b))+weight1 (b*χ)*fermiTrace (exp (-b))

theorem total_formula{b χ:ℝ}(bp:0 < b):total b χ=totalFormula b χ:=by
  have H:=actual_charged_trace (exp_pos (-b)).le (exp_lt_one_iff.mpr (neg_lt_zero.mpr bp)) (b*χ)
  unfold total totalFormula ZB ZF
  rw [H.1.tsum_eq,H.2.tsum_eq]

theorem total_continuous{χ:ℝ}:ContinuousOn (fun b=>total b χ) (Ioi (0:ℝ)):=by
  intro b hb
  have bp:0 < b:=hb
  have Q:1-exp (-b)^2≠0:=(sub_pos.mpr (pow_lt_one₀ (exp_pos _).le (exp_lt_one_iff.mpr (neg_lt_zero.mpr bp)) (by decide:2≠0))).ne'
  have Y:ContinuousAt (fun t:ℝ=>exp (-t)) b:=by fun_prop
  have Den:ContinuousAt (fun t:ℝ=>(1-exp (-t)^2)^3) b:=(continuousAt_const.sub (Y.pow 2)).pow 3
  have DZ:(1-exp (-b)^2)^3≠0:=pow_ne_zero _ Q
  have S:ContinuousAt (fun t=>scalarTrace (exp (-t))) b:=((Y.pow 2).mul ((Y.pow 2).const_add 1)).div Den DZ
  have V:ContinuousAt (fun t=>vectorTrace (exp (-t))) b:=(((Y.pow 4).const_mul 6).sub ((Y.pow 6).const_mul 2)).div Den DZ
  have F:ContinuousAt (fun t=>fermiTrace (exp (-t))) b:=((Y.pow 3).const_mul 4).div Den DZ
  have W2:ContinuousAt (fun t=>weight2 (t*χ)) b:=by unfold weight2;fun_prop
  have W1:ContinuousAt (fun t=>weight1 (t*χ)) b:=by unfold weight1;fun_prop
  have C:ContinuousAt (fun b=>totalFormula b χ) b:=((W2.mul S).add V).add (W1.mul F)
  have E:(fun d=>total d χ)=ᶠ[𝓝 b] (fun d=>totalFormula d χ):=by
    filter_upwards [Ioi_mem_nhds bp] with d hd
    exact total_formula hd
  exact (C.congr_of_eventuallyEq E).continuousWithinAt

theorem species_lowT{χ:ℝ}(H:|χ|<1)(j:ℕ):
    Tendsto (fun b=>speciesTrace b χ j) atTop (𝓝 0):=by
  have D(i:Fin 6):Tendsto (fun b=>deg j i*fug b χ j i) atTop (𝓝 0):=by
    have G:0 < gap χ j i:=gap_pos H j i
    have T:Tendsto (fun b:ℝ=>-b*gap χ j i) atTop atBot:=by
      convert tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr G) using 1
      funext b;change -b*gap χ j i=-(gap χ j i)*b;ring
    simpa [fug] using (tendsto_exp_atBot.comp T).const_mul (deg j i)
  unfold speciesTrace
  have L:=tendsto_finsetSum Finset.univ (fun i (_:i∈(Finset.univ:Finset (Fin 6)))=>D i)
  simpa using L

theorem total_lowT{χ:ℝ}(H:|χ|<1):
    Tendsto (fun b=>total b χ) atTop (𝓝 0):=by
  have S:= (actual_species_sum (χ:=χ) (by norm_num:0 < (1:ℝ))).summable
  have U:∀ᶠ b:ℝ in atTop, ∀j:ℕ,‖speciesTrace b χ j‖ ≤ speciesTrace 1 χ j:=by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with b hb j
    rw [Real.norm_eq_abs,abs_of_nonneg (speciesTrace_nonneg b χ j)]
    exact (speciesTrace_strict H hb j).le
  have L:=tendsto_tsum_of_dominated_convergence S (species_lowT H) U
  simp only [tsum_zero] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b bp
  exact (actual_species_sum (χ:=χ) bp).tsum_eq

theorem total_exceeds_one_near_zero(χ:ℝ):
    ∀ᶠ b:ℝ in 𝓝[>] 0,1 < total b χ:=by
  have C:ContinuousAt (fun b:ℝ=>speciesTrace b χ 0) 0:=by
    unfold speciesTrace fug
    fun_prop
  have V:1 < speciesTrace 0 χ 0:=by
    unfold speciesTrace fug
    simp [Fin.sum_univ_six,deg]
    norm_num
  have E:∀ᶠ b:ℝ in 𝓝 0,1 < speciesTrace b χ 0:=C (Ioi_mem_nhds V)
  filter_upwards [E.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with b hb bp
  have H:=actual_species_sum (χ:=χ) (show 0 < b from bp)
  have L:=H.summable.le_tsum 0 (fun j _=>speciesTrace_nonneg b χ j)
  rw [H.tsum_eq] at L
  exact hb.trans_le L

theorem charged_hagedorn_unique{χ:ℝ}(H:|χ|<1):
    ∃! b:ℝ,0 < b ∧ total b χ=1:=by
  have near:=total_exceeds_one_near_zero χ
  have N:∃b:ℝ,0 < b ∧ 1 < total b χ:=by
    obtain ⟨b,bp,hb⟩:=(near.and self_mem_nhdsWithin).exists
    exact ⟨b,hb,bp⟩
  obtain ⟨lo,lp,L⟩:=N
  have hi:∃b:ℝ,lo<b ∧ total b χ<1:=((eventually_gt_atTop lo).and ((total_lowT H).eventually_lt_const (by norm_num))).exists
  obtain ⟨hi,h1,R⟩:=hi
  have C:ContinuousOn (fun b=>total b χ) (Icc lo hi):=total_continuous.mono (fun b hb=>lp.trans_le hb.1)
  obtain ⟨v,hv,V⟩:=intermediate_value_Icc' h1.le C ⟨R.le,L.le⟩
  have vp:0 < v:=lp.trans_le hv.1
  refine ⟨v,⟨vp,V⟩,?_⟩
  intro w hw
  exact (total_strictAnti H).injOn hw.1 vp (hw.2.trans V.symm)

def modeCost(b χ:ℝ)(n:ℕ):ℝ:=1-ZB (exp (-(n:ℝ)*b)) ((n:ℝ)*b*χ)+(-1:ℝ)^n*ZF (exp (-(n:ℝ)*b)) ((n:ℝ)*b*χ)

theorem charged_winding_cost_lower{b χ:ℝ}(bp:0 < b){n:ℕ}(hn:0 < n):
    1-total ((n:ℝ)*b) χ ≤ modeCost b χ n:=by
  have np:0 < (n:ℝ)*b:=by positivity
  have H:=actual_charged_trace (exp_pos (-(n:ℝ)*b)).le
    (exp_lt_one_iff.mpr (by linarith)) ((n:ℝ)*b*χ)
  have F:0 ≤ ZF (exp (-(n:ℝ)*b)) ((n:ℝ)*b*χ):=by
    unfold ZF
    rw [H.2.tsum_eq]
    unfold weight1 fermiTrace
    have Y:exp (-(n:ℝ)*b)<1:=exp_lt_one_iff.mpr (by linarith)
    have Q:0 < 1-exp (-(n:ℝ)*b)^2:=sub_pos.mpr (pow_lt_one₀ (exp_pos _).le Y (by decide:2≠0))
    positivity
  have N:-1 ≤ (-1:ℝ)^n:=by
    have A:|(-1:ℝ)^n|=1:=by simp
    exact (abs_le.mp A.le).1
  unfold modeCost total
  rw [show -((n:ℝ)*b)=-(n:ℝ)*b by ring]
  nlinarith only [mul_nonneg (show 0 ≤ 1+(-1:ℝ)^n by linarith) F]

theorem charged_first_critical{b χ:ℝ}(bp:0 < b)(H:|χ|<1)(E:total b χ=1):
    modeCost b χ 1=0 ∧ ∀n:ℕ,1 < n→0 < modeCost b χ n:=by
  constructor
  · unfold modeCost
    simp [total] at E ⊢
    linarith
  · intro n hn
    have np:0 < (n:ℝ)*b:=by positivity
    have n1:(1:ℝ)<(n:ℝ):=by exact_mod_cast hn
    have h:b<(n:ℝ)*b:=by simpa using mul_lt_mul_of_pos_right n1 bp

    have L:total ((n:ℝ)*b) χ<total b χ:=total_strictAnti H bp np h
    rw [E] at L
    have P:=sub_pos.mpr L
    exact P.trans_le (charged_winding_cost_lower bp (by omega))

#print axioms charged_hagedorn_unique
#print axioms charged_first_critical
end AdS5CFT4.Moduli.ChargedLetters
