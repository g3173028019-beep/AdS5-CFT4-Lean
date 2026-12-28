import AdS5CFT4.Protected.DilatinoBreathingWitten
import AdS5CFT4.Protected.InternalG3TauSourceLocal
noncomputable section
namespace AdS5CFT4.Protected.DilatinoGaugeWard
open AdS5CFT4.Protected.DilatinoWitten (E4 Dual Y B slashY Bsub Banti sourceC col row density_product)
open AdS5CFT4.Protected.Dilatino AdS5CFT4.Protected.RS5
open AdS5CFT4.Protected.InternalG3Tau.ExtremeSource (sourceNorm bulk short shape moved shape_integrable shape_unit_mass actual_heavy_shape bulk_factor short_pos moved_cont moved_short_cont)
open AdS5CFT4.Protected.Witten (mass_four)
open AdS5CFT4.Protected.Witten.Contact (Kraw)
open AdS5CFT4.SUSY.SchurKK Matrix Finset Real MeasureTheory Filter Set
open scoped Topology
/-- Actual reversed spinOrdinary derivative contraction for the barred
Euclidean Dirac covector. -/
lemma row_flat(n:ℕ)(X:I→ℂ)(h:ℂ)(w:V)(hQ:Q X≠0):
 (∑i:I,spinOrdinary n X h (Γ i *ᵥw) i)=
 (h*((n:ℂ)-1/2)/X 0) • (S X *ᵥ(Γ 0 *ᵥw))+((5-2*(n:ℂ))*h) • w:=by
 unfold spinOrdinary
 rw [sum_add_distrib]
 have H:(∑i:I,hgrad n X h i • (S X *ᵥ(Γ i *ᵥw)))=S X *ᵥ(∑i:I,Γ i *ᵥ(hgrad n X h i • w)):=by
   simp_rw [Matrix.mulVec_sum,Matrix.mulVec_smul]
 have E:(∑i:I,h • (Γ i *ᵥ(Γ i *ᵥw)))=(5*h) • w:=by
   simp_rw [Matrix.mulVec_mulVec,gamma_square,Matrix.one_mulVec]
   calc _=(5:ℂ)•(h•w):=by simp [←Nat.cast_smul_eq_nsmul ℂ]
        _=_:=by rw [smul_smul]
 rw [H,E,hgrad_cliff,Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul,slash_square_apply,smul_smul]
 rw [show 2*(n:ℂ)*h/Q X*Q X=2*(n:ℂ)*h from div_mul_cancel₀ _ hQ];module
lemma row_move(β:Dual)(hβ:∀v:V,β (Γ 0 *ᵥv)=β v)(X:I→ℂ)(w:V):β (S X *ᵥ(Γ 0 *ᵥw))=2*X 0*β w-β (S X *ᵥw):=by
 have E:=congrArg β (slash_move X 0 w)
 rw [hβ,map_sub,map_smul,smul_eq_mul] at E;linear_combination E
theorem actual_row_dirac(n:ℕ)(X:I→ℂ)(h:ℂ)(β:Dual)(w:V)(hβ:∀v:V,β (Γ 0 *ᵥv)=β v)(hz:X 0≠0)(hQ:Q X≠0):
 X 0*β (∑i:I,spinOrdinary n X h (Γ i *ᵥw) i)-2*β (h • (S X *ᵥ(Γ 0 *ᵥw)))= -((n:ℂ)-5/2)*β (h • (S X *ᵥw)):=by
 rw [row_flat n X h w hQ]
 simp only [map_add,map_smul,smul_eq_mul,row_move β hβ X w]
 field_simp [hz] <;>ring
theorem current_jet_zero(n:ℕ)(Xa Xb:I→ℂ)(ha hb:ℂ)(β:Dual)(w:V)
 (hβ:∀v:V,β (Γ 0 *ᵥv)=β v)(hw:Γ 0 *ᵥw= -w)(hza:Xa 0≠0)(hz:Xa 0=Xb 0)(hQa:Q Xa≠0)(hQb:Q Xb≠0):
 Xa 0*(β (∑i:I,spinOrdinary n Xa ha (Γ i *ᵥ(hb • (S Xb *ᵥw))) i)+
 β (ha • (S Xa *ᵥ(∑i:I,Γ i *ᵥspinOrdinary n Xb hb w i))))-
 4*β (ha • (S Xa *ᵥ(Γ 0 *ᵥ(hb • (S Xb *ᵥw)))))=0:=by
 have A:=actual_row_dirac n Xa ha β (hb • (S Xb *ᵥw)) hβ hza hQa
 have B:=true_spin_row n Xb hb w (-1) (by simpa using hw) (by rwa [←hz]) hQb
 have C:=congrArg (fun v:V=>β (ha • (S Xa *ᵥv))) B
 simp only [Matrix.mulVec_add,Matrix.mulVec_sub,Matrix.mulVec_smul,smul_add,smul_sub,smul_smul,map_add,map_sub,map_smul,smul_eq_mul,Matrix.mulVec_zero,smul_zero,map_zero] at C A ⊢
 rw [←hz] at C
 linear_combination A+C
lemma local_radial_numerator(z:ℝ)(u v:E4)(β:Dual)(w:V)(hβ:∀χ:V,β (Γ 0 *ᵥχ)=β χ)(hw:Γ 0 *ᵥw= -w):
 β (S (CX (Y z u)) *ᵥ(Γ 0 *ᵥ(S (CX (Y z v)) *ᵥw)))=(z:ℂ)*β ((B u+B v)*ᵥw):=by
 have h0:β w=0:=by have H:=hβ w;rw [hw,map_neg] at H;linear_combination (-1/2)*H
 have E:Γ 0 *ᵥ(B u *ᵥ(B v *ᵥw))= -(B u *ᵥ(B v *ᵥw)):=by rw [Banti,Banti,hw];simp [Matrix.mulVec_neg]
 have H2:β (B u *ᵥ(B v *ᵥw))=0:=by have H:=hβ (B u *ᵥ(B v *ᵥw));rw [E,map_neg] at H;linear_combination (-1/2)*H
 rw [slashY,slashY]
 simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,map_add,map_smul,smul_eq_mul]
 simp only [Banti,hw,Matrix.mulVec_neg,map_neg,neg_neg,hβ,h0,H2]
 ring
lemma norm_match(n:ℕ)(hn:2<n):sourceNorm n=sourceC n:=by
 unfold sourceNorm sourceC;rw [mass_four (by exact_mod_cast hn)]
 field_simp [pi_pos.ne',show (n:ℝ)-1≠0 by linarith [show (2:ℝ)<n by exact_mod_cast hn],show (n:ℝ)-2≠0 by linarith [show (2:ℝ)<n by exact_mod_cast hn]] <;>ring
lemma original_bulk(n:ℕ)(hn:2<n)(z:ℝ)(X a:E4):bulk n z X a=sourceC n*Kraw n z X a:=by unfold bulk Kraw;rw [norm_match n hn,Real.rpow_natCast]
def peak(n:ℕ)(z:ℝ)(X a b:E4):ℝ:=z⁻¹^4*bulk n z X a*bulk n z X b
def radial(n:ℕ)(z:ℝ)(X a b:E4)(β:Dual)(w:V):ℂ:=((z:ℂ)⁻¹)^4*row n z (X-a) β (Γ 0 *ᵥcol n z (X-b) w)
def bilinear(X a b:E4)(β:Dual)(w:V):ℂ:=β ((B (X-a)+B (X-b))*ᵥw)
theorem true_radial(n:ℕ)(hn:2<n)(z:ℝ)(hz:0<z)(X a b:E4)(β:Dual)(w:V)(hβ:∀χ:V,β (Γ 0 *ᵥχ)=β χ)(hw:Γ 0 *ᵥw= -w):radial n z X a b β w= -(peak n z X a b:ℂ)*bilinear X a b β w:=by
 unfold radial DilatinoWitten.row DilatinoWitten.col spinKernel peak bilinear
 simp only [Matrix.mulVec_smul,map_smul,smul_eq_mul,smul_smul]
 rw [local_radial_numerator z _ _ β w hβ hw, original_bulk n hn z X a,original_bulk n hn z X b]
 have E:=congrArg (fun r:ℝ=>(r:ℂ)) (density_product n z hz X a b)
 push_cast at E ⊢
 calc _= -((z:ℂ)⁻¹)^4*(sourceC (n:ℝ):ℂ)^2*((z:ℂ)*(density n (Y z (X-a)):ℂ)*(density n (Y z (X-b)):ℂ))*β ((B (X-a)+B (X-b))*ᵥw):=by ring
      _=_:=by rw [E];ring
lemma actual_scaled_peak(n:ℕ)(z:ℝ)(hz:0<z)(a b v:E4):z^4*peak n z (moved z a v) a b=sourceNorm n*shape n v*short n z (moved z a v) b:=by
 unfold peak;rw [actual_heavy_shape n z hz,bulk_factor n z]
 calc _=sourceNorm n*shape n v*short n z (moved z a v) b*(z*z⁻¹)^4*(z⁻¹*z)^n:=by rw [mul_pow,mul_pow];ring
      _=_:=by rw [mul_inv_cancel₀ hz.ne',inv_mul_cancel₀ hz.ne',one_pow,one_pow,mul_one,mul_one]
lemma affineC(z:ℝ)(hz:0<z)(a:E4)(F:E4→ℂ):
 (∫X:E4,F X)=∫v:E4,(z:ℂ)^4*F (moved z a v):=by
 rw [integral_const_mul];unfold moved
 let G:=fun v:E4=>F (a+v)
 change _=(z:ℂ)^4*∫v:E4,G (z•v)
 rw [Measure.integral_comp_smul_of_nonneg volume G z (hR:=hz.le),show Module.finrank ℝ E4=4 by simp [E4,AdS5CFT4.Protected.Witten.E]]
 unfold G;rw [integral_add_left_eq_self F a]
 simp only [Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_inv];field_simp [show (z:ℂ)≠0 by exact_mod_cast hz.ne']
def scTest(n:ℕ)(z:ℝ)(a b v:E4)(χ:E4→ℂ):ℂ:= (shape n v:ℂ)*χ (moved z a v)*(short n z (moved z a v) b:ℂ)
/-- Exact local measured Ward kernel, any bounded measurable complex
test continuous at a and supported away from b. -/
theorem local_peak(n:ℕ)(hn:2<n){e M:ℝ}(he:0<e){a b:E4}(hab:a≠b)
 (χ:E4→ℂ)(hm:Measurable χ)(hc:ContinuousAt χ a)(bd:∀X,‖χ X‖≤M)(supp:∀X,χ X≠0→e≤dist X b^2):
 Tendsto (fun z:ℝ=>∫ X:E4,χ X*(peak n z X a b:ℂ)) (𝓝[>] 0)
 (𝓝 ((sourceNorm n:ℂ)*χ a*(short n 0 a b:ℂ))):=by
 have I:=shape_integrable n hn
 have hM:0≤M:=(norm_nonneg _).trans (bd a)
 let G:=fun v:E4=>(shape n v:ℂ)*χ a*(short n 0 a b:ℂ)
 have T:Tendsto (fun z:ℝ=>∫v:E4,scTest n z a b v χ) (𝓝[>] 0) (𝓝 (∫v:E4,G v)):=by
   apply tendsto_integral_filter_of_dominated_convergence (fun v:E4=>‖shape n v‖*(M*(e^n)⁻¹))
   · filter_upwards [self_mem_nhdsWithin] with z hz
     unfold scTest
     have A:Measurable (fun v:E4=>moved z a v):=by unfold moved;fun_prop
     have B:Measurable (fun v:E4=>(short n z (moved z a v) b:ℂ)):=by unfold short moved;fun_prop
     exact (I.ofReal.aestronglyMeasurable.mul (hm.comp A).aestronglyMeasurable).mul B.aestronglyMeasurable
   · filter_upwards [self_mem_nhdsWithin] with z hz
     exact ae_of_all _ (fun v=>by
       unfold scTest
       by_cases Z:χ (moved z a v)=0
       · simp [Z];positivity
       have S:e≤dist (moved z a v) b^2:=supp _ Z
       have J:short n z (moved z a v) b≤(e^n)⁻¹:=by
         unfold short;simpa only [one_div] using one_div_le_one_div_of_le (pow_pos he n) (pow_le_pow_left₀ he.le (by linarith [sq_nonneg z]:e≤dist (moved z a v) b^2+z^2) n)
       rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs (short ..),abs_of_pos (short_pos n hz ..),mul_assoc]
       exact mul_le_mul_of_nonneg_left (mul_le_mul (bd _) J (short_pos n hz ..).le hM) (norm_nonneg _))
   · exact I.norm.mul_const _
   · exact ae_of_all _ (fun v=>by
       have A:Tendsto (fun z:ℝ=>moved z a v) (𝓝 0) (𝓝 a):=by simpa [moved] using ((moved_cont a v).continuousAt (x:=0)).tendsto
       have B:ContinuousAt (fun z:ℝ=>(short n z (moved z a v) b:ℂ)) 0:=Complex.continuous_ofReal.continuousAt.comp (moved_short_cont n a v b hab)
       have C:=((hc.tendsto.comp A).const_mul (shape n v:ℂ)).mul B.tendsto
       simpa [scTest,G,moved] using C.mono_left nhdsWithin_le_nhds)
 have J:(∫v:E4,G v)=χ a*(short n 0 a b:ℂ):=by
   have E(v:E4):G v=(χ a*(short n 0 a b:ℂ))*(shape n v:ℂ):=by unfold G;ring
   simp_rw [E];rw [integral_const_mul]
   have Ieq:(∫v:E4,(shape n v:ℂ))=Complex.ofReal (∫v:E4,shape n v):=integral_ofReal
   rw [Ieq,shape_unit_mass n hn];simp
 rw [J] at T
 have R:=T.const_mul (sourceNorm n:ℂ)
 rw [←mul_assoc] at R
 apply R.congr'
 filter_upwards [self_mem_nhdsWithin] with z hz
 rw [affineC z hz a (fun X=>χ X*(peak n z X a b:ℂ)),←integral_const_mul]
 apply integral_congr_ae;filter_upwards with v
 have E:=congrArg (fun r:ℝ=>(r:ℂ)) (actual_scaled_peak n z hz a b v)
 push_cast at E
 unfold scTest;rw [show (z:ℂ)^4*(χ (moved z a v)*(peak n z (moved z a v) a b:ℂ))=χ (moved z a v)*((z:ℂ)^4*(peak n z (moved z a v) a b:ℂ)) by ring,E];ring
lemma Bzero:B (0:E4)=0:=by unfold B S; simp [CX,Y,Fin.sum_univ_succ]
/-- Inward +z flux at a reads minus the separated boundary spinor
slash; the reverse source placement changes sign. Physical charge
multiplies by the independently measured Hopf charge. -/
theorem ward_a(n:ℕ)(hn:2<n){e M:ℝ}(he:0<e){a b:E4}(hab:a≠b)(φ:E4→ℂ)(β:Dual)(w:V)(hβ:∀χ:V,β (Γ 0 *ᵥχ)=β χ)(hw:Γ 0 *ᵥw= -w)
 (hm:Measurable (fun X=>φ X*bilinear X a b β w))(hc:ContinuousAt (fun X=>φ X*bilinear X a b β w) a)
 (bd:∀X,‖φ X*bilinear X a b β w‖≤M)(supp:∀X,φ X*bilinear X a b β w≠0→e≤dist X b^2):
 Tendsto (fun z:ℝ=>∫X:E4,φ X*radial n z X a b β w) (𝓝[>] 0)
 (𝓝 (-(sourceC n:ℂ)*φ a*β (B (a-b)*ᵥw)*(short n 0 a b:ℂ))):=by
 have R:=(local_peak n hn he hab (fun X=>φ X*bilinear X a b β w) hm hc bd supp).neg
 simp only [norm_match n hn,bilinear,sub_self,Bzero,zero_add] at R
 have E:-((sourceC n:ℂ)*(φ a*β (B (a-b)*ᵥw))*(short n 0 a b:ℂ))=-(sourceC n:ℂ)*φ a*β (B (a-b)*ᵥw)*(short n 0 a b:ℂ):=by ring
 rw [E] at R
 apply R.congr'
 filter_upwards [self_mem_nhdsWithin] with z hz
 rw [←integral_neg];apply integral_congr_ae;filter_upwards with X
 rw [true_radial n hn z hz X a b β w hβ hw];unfold bilinear;ring
#print axioms actual_row_dirac
#print axioms current_jet_zero
#print axioms true_radial
#print axioms local_peak
#print axioms ward_a
end AdS5CFT4.Protected.DilatinoGaugeWard
