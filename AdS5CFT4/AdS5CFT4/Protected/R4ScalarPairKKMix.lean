import AdS5CFT4.Protected.R4ScalarPairBox
import AdS5CFT4.Protected.KKScalarBubbleFlat10
noncomputable section
namespace AdS5CFT4.Protected.R4ScalarPair
open Real Filter Set Finset Matrix MeasureTheory
open AdS5CFT4.Moduli.GlobalKG
open AdS5CFT4.Moduli.Global (area3)
open AdS5CFT4.Protected.GlobalQuartic (normalizedMode)
open AdS5CFT4.Protected.GlobalBubbleContact (singleMeasure actual_single_measure actual_primary_weight)
open AdS5CFT4.Protected.KKScalarBubble (B dim actual_all_weight vol5 physical_vol5 actual_flatRho10 flatRho10)
open AdS5CFT4.Protected.BulkBubbleAdS5 (weight weight_pos massSq)
open scoped Interval Topology
abbrev Ch(h:ℕ):=Fin (h+1)
def amp(h:ℕ)(k:Ch h):ℝ:=sqrt (2*AdS5CFT4.Protected.S5Heat.multiplicity k*weight ((k:ℝ)+4) ((k:ℝ)+4) (h-k))
lemma mult_pos(k:ℕ):0<AdS5CFT4.Protected.S5Heat.multiplicity k:=by
 unfold AdS5CFT4.Protected.S5Heat.multiplicity
 have H:0<(k:ℝ)+2:=by positivity
 have E:0<((k:ℝ)+2)^2-1:=by nlinarith [show 0≤(k:ℝ) by positivity]
 rw [show ((k:ℝ)+2)^4-((k:ℝ)+2)^2=((k:ℝ)+2)^2*(((k:ℝ)+2)^2-1) by ring]
 positivity
lemma ampSq(h:ℕ)(k:Ch h):amp h k^2=2*AdS5CFT4.Protected.S5Heat.multiplicity k*weight ((k:ℝ)+4) ((k:ℝ)+4) (h-k):=by
 unfold amp
 apply sq_sqrt
 exact mul_nonneg (mul_nonneg (by norm_num) (mult_pos k).le) (weight_pos _ _ (by linarith [Nat.cast_nonneg (α:=ℝ) (k:ℕ)]) (by linarith [Nat.cast_nonneg (α:=ℝ) (k:ℕ)]) _).le
lemma ampNorm(h:ℕ):(∑ k:Ch h,amp h k^2)=2*B h:=by
 simp_rw [ampSq,mul_assoc,←mul_sum]
 congr 1
 rw [←actual_all_weight h]
 exact Fin.sum_univ_eq_sum_range (fun k:ℕ=>AdS5CFT4.Protected.S5Heat.multiplicity k*weight ((k:ℝ)+4) ((k:ℝ)+4) (h-k)) (h+1)
lemma Bpos(h:ℕ):0<B h:=by unfold B;positivity
lemma dpos(h:ℕ):4≤dim h:=by unfold dim;linarith [Nat.cast_nonneg (α:=ℝ) h]
lemma box2_scale(L d a:ℝ)(u:ℝ→ℝ)(x:ℝ):box L d (box L d (fun y=>a*u y)) x=a*box L d (box L d u) x:=by
 rw [show box L d (fun y=>a*u y)=fun y=>a*box L d u y by funext y;rw [box_scale],box_scale]
def measuredMix(L g:ℝ)(h:ℕ)(i j:Ch h):ℝ:=g/(4*L^3)*area3.real univ*
 (∫x in (0:ℝ)..1,volume L x*box L (dim h) (box L (dim h) (fun y=>amp h i*normalizedMode L (dim h) y)) x*
   box L (dim h) (box L (dim h) (fun y=>amp h j*normalizedMode L (dim h) y)) x)
def coeffM(L g:ℝ)(h:ℕ):ℝ:=g/(4*L^3)*(massSq L (dim h))^4*singleMeasure L (dim h)
def ham(L g:ℝ)(h:ℕ):Matrix (Ch h) (Ch h) ℝ:=fun i j=>measuredMix L g h i j
def eigenM(L g:ℝ)(h:ℕ):ℝ:=g*(massSq L (dim h))^4*B h/(4*L*(dim h-2))
theorem actual_matrix(L g:ℝ)(HL:0<L)(h:ℕ)(i j:Ch h):ham L g h i j=coeffM L g h*amp h i*amp h j:=by
 have E:(∫x in (0:ℝ)..1,volume L x*box L (dim h) (box L (dim h) (fun y=>amp h i*normalizedMode L (dim h) y)) x*
   box L (dim h) (box L (dim h) (fun y=>amp h j*normalizedMode L (dim h) y)) x)=
 ((massSq L (dim h))^4*amp h i*amp h j)*(∫x in (0:ℝ)..1,volume L x*normalizedMode L (dim h) x^2):=by
   rw [←intervalIntegral.integral_const_mul]
   apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one;intro x H
   dsimp only
   rw [box2_scale,box2_scale,actual_box_square L (dim h) HL x H.1 H.2]
   ring
 unfold ham measuredMix coeffM singleMeasure
 rw [E];ring
lemma eig_read(L g:ℝ)(HL:0<L)(h:ℕ):coeffM L g h*(2*B h)=eigenM L g h:=by
 unfold coeffM eigenM
 rw [actual_single_measure HL (dpos h)]
 have H : dim h-2≠0 := by linarith [dpos h]
 field_simp [HL.ne',H] <;>ring
theorem actual_collective(L g:ℝ)(HL:0<L)(h:ℕ)(i:Ch h):(ham L g h *ᵥ amp h) i=eigenM L g h*amp h i:=by
 unfold Matrix.mulVec dotProduct
 simp_rw [actual_matrix L g HL]
 calc
  _=coeffM L g h*amp h i*(∑ j:Ch h,amp h j^2):=by rw [mul_sum];apply sum_congr rfl;intro j _;ring
  _=_:=by rw [ampNorm,show coeffM L g h*amp h i*(2*B h)=coeffM L g h*(2*B h)*amp h i by ring,eig_read L g HL]
theorem actual_perp(L g:ℝ)(HL:0<L)(h:ℕ)(v:Ch h→ℝ)(H:dotProduct (amp h) v=0):ham L g h *ᵥ v=0:=by
 funext i;unfold Matrix.mulVec;unfold dotProduct at H ⊢
 simp_rw [actual_matrix L g HL]
 calc
  _=coeffM L g h*amp h i*(∑ j:Ch h,amp h j*v j):=by rw [mul_sum];apply sum_congr rfl;intro j _;ring
  _=0:=by rw [H,mul_zero]
def poly14(h:ℝ):ℝ:=(h+1)*(h+2)^5*(h+3)^2*(h+4)^5*(h+5)
theorem actual_eigen_poly(L g:ℝ)(HL:0<L)(h:ℕ):eigenM L g h=2*g/(105*π^2*L^9)*poly14 h:=by
 have H:0≤(h:ℝ):=Nat.cast_nonneg h
 unfold eigenM massSq dim B poly14
 rw [show 2*(h:ℝ)+8-2=2*(h+3) by ring,show 2*(h:ℝ)+8-4=2*(h+2) by ring,show 2*(h:ℝ)+8=2*(h+4) by ring]
 field_simp [HL.ne',pi_ne_zero,show (h:ℝ)+3≠0 by positivity] <;>ring
theorem actual_flat_coefficient(L g t:ℝ)(HL:0<L)(T:0<t):
 (g*vol5 L)*(2*t/L)^8*flatRho10 (2*t/L)=2*g/(105*π^2*L^9)*t^14:=by
 rw [actual_flatRho10 (by positivity),physical_vol5]
 field_simp [HL.ne',pi_ne_zero] <;>ring

def gFive(G5 a:ℝ):ℝ:= -(8*π*G5)*AdS5CFT4.Localization.IIBR4Constant.zeta 3*a^3/32
lemma physical_prefactor(L G5 a N R:ℝ)(HL:0<L)(HG:0<G5)(Ha:0<a)(HN:0<N)(HR:0<R)
 (D:π*L^3/(8*G5)=N^2/4)(S:L^2=R*a):
 2*gFive G5 a/(105*π^2*L^9)= -AdS5CFT4.Localization.IIBR4Constant.zeta 3/(420*N^2*R^3):=by
 have H:π*L^3*4=N^2*(8*G5):=(div_eq_div_iff (by positivity:8*G5≠0) (by norm_num: (4:ℝ)≠0)).1 D
 have K:8*π*G5=4*π^2*L^3/N^2:=by
   apply (eq_div_iff (pow_ne_zero 2 HN.ne')).2
   linear_combination -π*H
 unfold gFive
 rw [K,show L^9=L^3*(R*a)^3 by rw [←S];ring]
 field_simp [HL.ne',HN.ne',HR.ne',Ha.ne',pi_ne_zero] <;>ring

def largeRead(x:ℝ):ℝ:=(1+x)*(1+2*x)^5*(1+3*x)^2*(1+4*x)^5*(1+5*x)
lemma scaled_poly(h:ℝ)(H:h≠0):poly14 h/h^14=largeRead (1/h):=by
 have E(k:ℝ):h+k=h*(1+k/h):=by field_simp [H]<;>ring
 unfold poly14 largeRead
 rw [E 1,E 2,E 3,E 4,E 5]
 simp only [mul_pow]
 field_simp [H]<;>ring
lemma actual_large(L g:ℝ)(HL:0<L):Tendsto (fun h:ℕ=>eigenM L g h/(h:ℝ)^14) atTop (𝓝 (2*g/(105*π^2*L^9))):=by
 have I:Tendsto (fun n:ℕ=>1/(n:ℝ)) atTop (𝓝 0):=by simpa [one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
 have C:Continuous largeRead:=by unfold largeRead;fun_prop
 have T:=((C.tendsto 0).comp I).const_mul (2*g/(105*π^2*L^9))
 simp only [Function.comp_apply,largeRead,mul_zero,add_zero,one_pow,mul_one] at T
 apply T.congr'
 filter_upwards [eventually_gt_atTop (0:ℕ)] with h H
 rw [actual_eigen_poly L g HL]
 change 2*g/(105*π^2*L^9)*largeRead (1/(h:ℝ)) = 2*g/(105*π^2*L^9)*poly14 (h:ℝ)/(h:ℝ)^14
 rw [←scaled_poly (h:ℝ) (by exact_mod_cast H.ne')]
 ring
#print axioms actual_matrix
#print axioms actual_collective
#print axioms actual_perp
#print axioms actual_eigen_poly
#print axioms actual_flat_coefficient
#print axioms physical_prefactor
#print axioms actual_large
end AdS5CFT4.Protected.R4ScalarPair
