import AdS5CFT4.Protected.BulkBubbleAdS5Spectrum
import AdS5CFT4.Localization.LatitudeMatsubara
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Selected BF scalar bulk loop response in H5. The earlier actual
principal harmonic KG and the literal positive bubble product fix
the pole multiplier: nu²+(Delta−2)². The spectral resolvent
prescription (without full Plancherel) and a subtraction at zero
are explicit physical choices. This is not the bare UV divergent
bubble or all IIB loops. Compare arXiv:1112.4845 Eq.90–94. -/
noncomputable section
namespace AdS5CFT4.Protected.BFBubbleResponse
open Real Filter MeasureTheory Set Finset
open scoped Topology
open AdS5CFT4.Protected.BulkBubbleAdS5 (weight)

def j (n:ℕ):ℝ:=(n:ℝ)+1
def halfTerm (n:ℕ):ℝ:=1/(4*j n^2-1)
def modeTerm (ν:ℝ)(n:ℕ):ℝ:=1/(4*j n^2+ν^2)
def subTerm (ν:ℝ)(n:ℕ):ℝ:=weight 2 2 n*(1/(ν^2+4*j n^2)-1/(4*j n^2))
def closed (ν:ℝ):ℝ:= -ν^3*coth (π*ν/2)/(128*π*(1+ν^2))
lemma j_pos (n:ℕ):0<j n:=by unfold j;positivity
lemma j_den (n:ℕ):0<4*j n^2-1:=by
 have H:(1:ℝ)≤j n:=by unfold j;linarith [Nat.cast_nonneg (α:=ℝ) n]
 nlinarith [sq_nonneg (j n-1)]
lemma weight_BF (n:ℕ):weight 2 2 n=j n^4/(2*π^2*(4*j n^2-1)):=by
 have hn:(0:ℝ)≤n:=Nat.cast_nonneg n
 have H:=j_den n
 unfold j at H ⊢
 unfold weight BulkBubbleAdS5.packet
 field_simp [Real.pi_ne_zero,H.ne',show (2:ℝ)+2+2*n-1≠0 by linarith,show (2:ℝ)+2+2*n-3≠0 by linarith] <;> ring
lemma half_partial (N:ℕ):∑ n∈range N,halfTerm n=(1:ℝ)/2-1/(2*(2*N+1)):=by
 induction N with
 | zero=>norm_num
 | succ N IH=>
   rw [sum_range_succ,IH]
   have H:=j_den N
   unfold halfTerm j at *
   push_cast
   field_simp [H.ne',show (2:ℝ)*(2*N+1)≠0 by positivity,show (2:ℝ)*(2*((N:ℝ)+1)+1)≠0 by positivity] <;> ring
lemma half_sum:HasSum halfTerm (1/2:ℝ):=by
 have H:Tendsto (fun n:ℕ=>1/(2*(2*(n:ℝ)+1))) atTop (𝓝 0):=by
   apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
   · intro n;positivity
   · intro n;exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
 apply (hasSum_iff_tendsto_nat_of_nonneg (fun n=>div_nonneg (by norm_num) (j_den n).le) _).2
 have T := (tendsto_const_nhds (x:=(1/2:ℝ))).sub H
 simp only [sub_zero] at T
 apply T.congr
 intro n
 change (1:ℝ)/2-1/(2*(2*(n:ℝ)+1)) = ∑ k∈range n,halfTerm k
 rw [half_partial]
lemma mode_sum (ν:ℝ)(hv:0<ν):HasSum (modeTerm ν) ((π*ν*coth (π*ν/2)-2)/(4*ν^2)):=by
 have M:=(AdS5CFT4.Localization.LatitudeMatsubara.boson (p:=ν/2) (by positivity)).mul_left (1/4:ℝ)
 convert M using 1
 · funext n;unfold modeTerm j AdS5CFT4.Localization.LatitudeMatsubara.mode
   have J:0<((ν/2)^2+((n:ℝ)+1)^2):=by positivity
   field_simp [J.ne',show (4:ℝ)*((n:ℝ)+1)^2+ν^2≠0 by positivity] <;>ring
 · rw [show π*(ν/2)=π*ν/2 by ring]
   field_simp [hv.ne'] <;>ring
lemma sub_partial_fraction (ν:ℝ)(n:ℕ):
 subTerm ν n= -ν^2/(32*π^2*(1+ν^2))*(halfTerm n+ν^2*modeTerm ν n):=by
 rw [subTerm,weight_BF]
 unfold halfTerm modeTerm
 have H:=j_pos n
 field_simp [Real.pi_ne_zero,(j_den n).ne',show 1+ν^2≠0 by positivity,show ν^2+4*j n^2≠0 by positivity,show 4*j n^2+ν^2≠0 by positivity] <;>ring_nf
 field_simp [show -1+j n^2*4≠0 by linarith [j_den n]] <;> ring

theorem actual_subtracted (ν:ℝ)(hv:0<ν):HasSum (subTerm ν) (closed ν):=by
 have S:=(half_sum.add ((mode_sum ν hv).mul_left (ν^2))).mul_left (-ν^2/(32*π^2*(1+ν^2)))
 convert S using 1
 · funext n;exact sub_partial_fraction ν n
 · unfold closed
   field_simp [hv.ne',Real.pi_ne_zero,show 1+ν^2≠0 by positivity] <;>ring
lemma zero_subtraction:HasSum (subTerm 0) 0:=by
 have E:subTerm 0=(fun _=>0):=by funext n;unfold subTerm;simp
 rw [E];exact hasSum_zero

/-- The unsubtracted spectral loop really is divergent already at zero. -/
theorem raw_zero_diverges:¬Summable (fun n:ℕ=>weight 2 2 n/(4*j n^2)):=by
 intro H
 have L(n:ℕ):1/(32*π^2)≤weight 2 2 n/(4*j n^2):=by
   rw [weight_BF]
   have P:j n≠0:=(j_pos n).ne'
   have E:j n^4/(2*π^2*(4*j n^2-1))/(4*j n^2)=(1/(8*π^2))*(j n^2/(4*j n^2-1)):=by
     field_simp [Real.pi_ne_zero,(j_den n).ne',P] <;>ring
   rw [E,show 1/(32*π^2)=(1/(8*π^2))*(1/4) by ring]
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   exact (le_div_iff₀ (j_den n)).2 (by linarith)
 have K:=H.tendsto_atTop_zero.eventually (Iio_mem_nhds (show (0:ℝ)<1/(32*π^2) by positivity))
 obtain ⟨n,hn⟩:=K.exists
 exact (not_lt_of_ge (L n)) hn

lemma coth_exp (x:ℝ)(hx:0<x):coth x=1+2/(exp (2*x)-1):=by
 rw [coth_eq_cosh_div_sinh,Real.cosh_eq,Real.sinh_eq,exp_neg]
 have E:1<exp x:=one_lt_exp_iff.mpr hx
 rw [show exp (2*x)=exp x^2 by rw [two_mul,exp_add,pow_two]]
 field_simp [(exp_pos _).ne',show exp x-(exp x)⁻¹≠0 by
    have J:(exp x)⁻¹<1:=inv_lt_one_of_one_lt₀ E;linarith,
    show exp x^2-1≠0 by nlinarith] <;>ring
lemma coth_limit:Tendsto (fun v:ℝ=>coth (π*v/2)) atTop (𝓝 1):=by
 have T:Tendsto (fun v:ℝ=>π*v) atTop atTop:=tendsto_id.const_mul_atTop Real.pi_pos
 have E:Tendsto (fun v:ℝ=>exp (π*v)) atTop atTop:=Real.tendsto_exp_atTop.comp T
 have D:Tendsto (fun v:ℝ=>exp (π*v)-1) atTop atTop:=by
   simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1:ℝ) E
 have Z:=((tendsto_inv_atTop_zero.comp D).const_mul (2:ℝ)).const_add 1
 have Z':Tendsto (fun v:ℝ=>1+2/(exp (π*v)-1)) atTop (𝓝 1):=by simpa [div_eq_mul_inv] using Z
 apply Z'.congr'
 filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
 rw [coth_exp _ (by positivity),show 2*(π*v/2)=π*v by ring]

theorem actual_high_energy:Tendsto (fun v:ℝ=>(∑' n,subTerm v n)/v) atTop (𝓝 (-1/(128*π))) :=by
 have I:Tendsto (fun v:ℝ=>v⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
 have J:Tendsto (fun v:ℝ=>(1+v⁻¹^2)⁻¹) atTop (𝓝 1):=by
   have C:=((I.pow 2).const_add 1).inv₀ (by norm_num)
   simpa using C
 have R:=(J.mul coth_limit).const_mul (-1/(128*π))
 have R':Tendsto (fun v:ℝ=> (-1/(128*π))*(1+v⁻¹^2)⁻¹*coth (π*v/2)) atTop (𝓝 (-1/(128*π))):=by simpa [mul_assoc] using R
 apply R'.congr'
 filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
 rw [(actual_subtracted v hv).tsum_eq]
 unfold closed
 field_simp [hv.ne',Real.pi_ne_zero,show 1+v^2≠0 by positivity,show 1+v⁻¹^2≠0 by positivity] <;>ring

/-- The actual flat massless density is rho(s)=sqrt(s)/(128π²).
In E=sqrt(s)>0, ds=2E dE, with the same zero-frequency subtraction. -/
def flatCut (p E:ℝ):ℝ:=E^2/(64*π^2)*(1/(p^2+E^2)-1/E^2)
theorem actual_flat_cut (p:ℝ)(hp:0<p):
 IntegrableOn (flatCut p) (Ioi 0) ∧ (∫E in Ioi 0,flatCut p E)= -p/(128*π):=by
 let f:ℝ→ℝ:=fun E=> (1+(p⁻¹*E)^2)⁻¹
 have F:Integrable f:=integrable_inv_one_add_mul_sq (inv_ne_zero hp.ne')
 have eq:EqOn (flatCut p) (fun E=> (-1/(64*π^2))*f E) (Ioi 0):=by
   intro E he
   have hE:0<E:=he
   unfold flatCut f
   field_simp [hp.ne',hE.ne',Real.pi_ne_zero,show p^2+E^2≠0 by positivity,show 1+(p⁻¹*E)^2≠0 by positivity] <;>ring
 refine ⟨(F.const_mul _).integrableOn.congr_fun eq.symm measurableSet_Ioi,?_⟩
 rw [setIntegral_congr_fun measurableSet_Ioi eq,integral_const_mul]
 have V:=integral_comp_mul_left_Ioi (fun x:ℝ=>(1+x^2)⁻¹) 0 (inv_pos.mpr hp)
 rw [mul_zero,smul_eq_mul,integral_Ioi_inv_one_add_sq,arctan_zero,sub_zero] at V
 change (∫E in Ioi 0,f E)=_ at V
 rw [V]
 simp only [inv_inv]
 field_simp [Real.pi_ne_zero] <;>ring
#print axioms actual_subtracted
#print axioms raw_zero_diverges
#print axioms actual_high_energy
#print axioms actual_flat_cut
end AdS5CFT4.Protected.BFBubbleResponse
