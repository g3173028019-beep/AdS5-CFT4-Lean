import AdS5CFT4.SUSY.RadialAngularCells
import AdS5CFT4.SUSY.PositiveCrossingShortDiagonal
/-! New wide physical real crossing reference at z=8/9,
so ρ=1/2, strictly beyond both standard integrated-bootstrap
regions of maximum radius ≤1/3. The actual BRR short source
bounds the positive ordinary long radial measure there, using
a rigorous uniform crossing-kernel margin. This is not a
postulated unknown correlator normalization. -/
noncomputable section
namespace AdS5CFT4.SUSY.IntegratedRadial
open Real Finset Filter PositiveCrossing RadialAngular
open scoped Topology

def wideLow:ℝ:=rho (1/9)
def wideHigh:ℝ:=rho (8/9)
def wideRatio:ℝ:=wideLow/wideHigh
lemma wideLow_pos:0<wideLow:=radial_pos (by norm_num) (by norm_num)
theorem wideHigh_exact:wideHigh=1/2:=by
 have E:sqrt (1/9:ℝ)=1/3:=by
   rw [show (1/9:ℝ)=(1/3:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num:0≤(1/3:ℝ))]
 unfold wideHigh rho
 rw [show (1:ℝ)-8/9=1/9 by norm_num,E]
 norm_num
lemma wideHigh_pos:0<wideHigh:=by rw [wideHigh_exact];norm_num
lemma wideLow_small:wideLow<59/2000:=by
 have H:(1941/2059:ℝ)<sqrt (8/9):=by
   have E:=sq_sqrt (by norm_num:0≤(8/9:ℝ))
   have N:=sqrt_nonneg (8/9:ℝ)
   by_contra! C
   have J:=mul_nonneg (show 0≤(1941/2059:ℝ)+sqrt (8/9) by positivity)
      (show 0≤(1941/2059:ℝ)-sqrt (8/9) by linarith)
   nlinarith
 unfold wideLow rho
 rw [show (1:ℝ)-1/9=8/9 by norm_num]
 apply (div_lt_iff₀ (by positivity:0<1+sqrt (8/9))).2
 linarith
theorem wide_ratio_bound:0<wideRatio∧wideRatio<59/1000:=by
 constructor
 · exact div_pos wideLow_pos wideHigh_pos
 · unfold wideRatio;rw [wideHigh_exact];linarith [wideLow_small]
lemma wideLow_le:wideLow≤wideHigh:=by rw [wideHigh_exact];linarith [wideLow_small]
theorem wide_margin{β:ℝ}(h:6≤β):
 1/15000≤(1/4096:ℝ)-4096*wideRatio^β:=by
 have P:=wide_ratio_bound
 have A:=rpow_le_rpow_of_exponent_ge P.1 (show wideRatio≤1 by linarith [P.2]) h
 have B:wideRatio^(6:ℝ)≤(59/1000:ℝ)^6:=by
   rw [show (6:ℝ)=(6:ℕ) by norm_num,rpow_natCast]
   exact pow_le_pow_left₀ P.1.le P.2.le _
 have D:wideRatio^β≤(59/1000:ℝ)^6:=A.trans B
 have E:(1/15000:ℝ)≤1/4096-4096*(59/1000:ℝ)^6:=by norm_num
 linarith [E,D]

structure WideRead(d:Datum) where
 low:ℝ
 high:ℝ
 low_sum:HasSum (fun k:ℕ=>d.radial.coeff k*wideLow^(d.dim+4+(k:ℝ))) low
 high_sum:HasSum (fun k:ℕ=>d.radial.coeff k*wideHigh^(d.dim+4+(k:ℝ))) high
lemma wide_high_nonneg(d:Datum)(w:WideRead d):0≤w.high:=by
 rw [←w.high_sum.tsum_eq]
 exact tsum_nonneg (fun k=>mul_nonneg (d.radial.nonneg _) (rpow_nonneg wideHigh_pos.le _))
theorem wide_positive_ratio(d:Datum)(w:WideRead d):
 w.low≤wideRatio^(d.dim+4)*w.high:=by
 have Q:wideLow^(d.dim+4)=wideRatio^(d.dim+4)*wideHigh^(d.dim+4):=by
   rw [wideRatio,div_rpow wideLow_pos.le wideHigh_pos.le,
       div_mul_cancel₀ _ (rpow_pos_of_pos wideHigh_pos _).ne']
 have A(k:ℕ):d.radial.coeff k*wideLow^(d.dim+4+(k:ℝ)) ≤
     wideRatio^(d.dim+4)*(d.radial.coeff k*wideHigh^(d.dim+4+(k:ℝ))):=by
   rw [rpow_add wideLow_pos,rpow_add wideHigh_pos,Q,rpow_natCast,rpow_natCast]
   have T:wideLow^k≤wideHigh^k:=pow_le_pow_left₀ wideLow_pos.le wideLow_le _
   calc
    _≤d.radial.coeff k*(wideRatio^(d.dim+4)*wideHigh^(d.dim+4))*wideHigh^k:=by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_left T (by positivity [d.radial.nonneg k,wide_ratio_bound.1,wideHigh_pos])
    _=_:=by ring
 have H:=w.high_sum.mul_left (wideRatio^(d.dim+4))
 rw [←w.low_sum.tsum_eq,←H.tsum_eq]
 exact w.low_sum.summable.tsum_le_tsum A H.summable

def wideKernel(L H:ℝ):ℝ:=(1/4096)*H-4096*L
theorem wide_actual_kernel(d:Datum)(w:WideRead d):
 w.high/15000≤wideKernel w.low w.high:=by
 have A:=wide_positive_ratio d w
 have B:=mul_le_mul_of_nonneg_right (wide_margin (long_gap d)) (wide_high_nonneg d w)
 unfold wideKernel
 linarith
lemma wide_kernel_prefactors(L H:ℝ):
 wideKernel L H=(1/9:ℝ)^4/(8/9:ℝ)^4*H-(8/9:ℝ)^4/(1/9:ℝ)^4*L:=by
 norm_num [wideKernel]

/-- BRR literal actual protected source at the new crossing
point, with the original Ward prefactor u^-2. -/
def wideShortSource(c:ℝ):ℝ:=
 -((1/9:ℝ)^4)*shortDiag c⁻¹ (8/9)+((8/9:ℝ)^4)*shortDiag c⁻¹ (1/9)-
 ((8/9:ℝ)^4-(1/9:ℝ)^4)-((8/9:ℝ)^2-(1/9:ℝ)^2)/c
theorem wide_reference_bound {ι:Type*}(d:ι→Datum)(w:∀i,WideRead (d i))(c:ℝ)
    (cross:HasSum (fun i=>weight (d i)*wideKernel (w i).low (w i).high) (wideShortSource c)):
 0≤wideShortSource c∧Summable (fun i=>weight (d i)*(w i).high)∧
 (∑'i,weight (d i)*(w i).high)≤15000*wideShortSource c:=by
 have P(i:ι):0≤weight (d i)*(w i).high:=
   mul_nonneg (weight_nonneg _) (wide_high_nonneg _ _)
 have Q(i:ι):weight (d i)*(w i).high≤15000*(weight (d i)*wideKernel (w i).low (w i).high):=by
   have A:(w i).high≤15000*wideKernel (w i).low (w i).high:=by linarith [wide_actual_kernel (d i) (w i)]
   calc _≤weight (d i)*(15000*wideKernel (w i).low (w i).high):=mul_le_mul_of_nonneg_left A (weight_nonneg _)
        _=_:=by ring
 have A(i:ι):0≤weight (d i)*wideKernel (w i).low (w i).high:=by linarith [P i,Q i]
 have B:=cross.mul_left 15000
 have C:=Summable.of_nonneg_of_le P Q B.summable
 refine ⟨?_,C,?_⟩
 · rw [←cross.tsum_eq];exact tsum_nonneg A
 · rw [←B.tsum_eq];exact C.tsum_le_tsum Q B.summable

theorem wide_reference_angular_cells {ι:Type*}(d:ι→AngularDatum)
    (w:∀i,WideRead (d i).toDatum)(c:ℝ)
    (cross:HasSum (fun i=>weight (d i).toDatum*wideKernel (w i).low (w i).high) (wideShortSource c)):
 Summable (angCell d wideHigh)∧(∑'p,angCell d wideHigh p)≤15000*wideShortSource c:=by
 obtain ⟨_,H,B⟩:=wide_reference_bound (baseData d) w c cross
 have F(i:ι):HasSum (fun k:ℕ=>radialCell (baseData d) wideHigh (i,k)) (weight (d i).toDatum*(w i).high):=by
   convert ((w i).high_sum.mul_left (weight (d i).toDatum)) using 1
   funext k;unfold radialCell cellEnergy baseData;ring
 have T:Summable (radialCell (baseData d) wideHigh):=by
   apply (summable_prod_of_nonneg (fun p=>cell_nonneg (baseData d) wideHigh_pos.le p)).2
   exact ⟨fun i=>(F i).summable,H.congr (fun i=>(F i).tsum_eq.symm)⟩
 obtain ⟨S,E⟩:=actual_angular_cell_sum d wideHigh_pos.le T
 refine ⟨S,?_⟩
 rw [E,T.tsum_prod' (fun i=>(F i).summable)]
 simpa only [(F _).tsum_eq,baseData] using B

#print axioms wide_margin
#print axioms wide_kernel_prefactors
#print axioms wide_reference_bound
#print axioms wide_reference_angular_cells
end AdS5CFT4.SUSY.IntegratedRadial
