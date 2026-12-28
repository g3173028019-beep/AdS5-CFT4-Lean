import AdS5CFT4.Protected.DilatinoBreathingWitten
noncomputable section
namespace AdS5CFT4.Protected.DilatinoExchange
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.Contact
open AdS5CFT4.Protected.DilatinoWitten AdS5CFT4.Protected.RS5
open AdS5CFT4.Protected.Dilatino AdS5CFT4.SUSY.SchurKK
open Real Complex MeasureTheory Set Matrix
open scoped Topology
abbrev E4:=AdS5CFT4.Protected.DilatinoWitten.E4
structure Sep(a b c e:E4):Prop where
 ab:a≠b
 ac:a≠c
 ae:a≠e
 bc:b≠c
 be:b≠e
 ce:c≠e

def D445:Data 4:=⟨3/2,5/2,5/2,by norm_num,by norm_num,by norm_num,by norm_num⟩
def density4(a b c e:E4)(P:Point 4):ℝ:=P.1^(-(5:ℝ))*Kraw 4 P.1 P.2 a*Kraw 4 P.1 P.2 b*Kraw 5 P.1 P.2 c*Kraw 5 P.1 P.2 e
lemma kernel_nonneg(n:ℝ)(P:Point 4)(a:E4)(H:0<P.1):0≤Kraw n P.1 P.2 a:=by unfold Kraw;positivity
/-- Whenever a boundary insertion is far, its full positive kernel is uniformly bounded. -/
lemma kernel_far(P:Point 4)(H:0<P.1)(a:E4)(D:ℝ)(HD:0<D)(Far:D/2≤dist P.2 a):Kraw 5 P.1 P.2 a≤(1/D)^5:=by
 have E:D*P.1≤dist P.2 a^2+P.1^2:=by nlinarith [sq_nonneg (P.1-D/2),mul_nonneg (sub_nonneg.mpr Far) (show 0≤dist P.2 a+D/2 by positivity)]
 have Q:0<dist P.2 a^2+P.1^2:=by positivity
 have L:P.1/(dist P.2 a^2+P.1^2)≤1/D:=by apply (div_le_div_iff₀ Q HD).2;simpa [mul_comm] using E
 unfold Kraw
 rw [show (5:ℝ)=(5:ℕ) by norm_num,Real.rpow_natCast]
 exact pow_le_pow_left₀ (by positivity) L 5
lemma far_pair(P:Point 4)(HP:0<P.1){c e:E4}(H:c≠e):
 Kraw 5 P.1 P.2 c*Kraw 5 P.1 P.2 e≤(1/dist c e)^5*(Kraw 5 P.1 P.2 c+Kraw 5 P.1 P.2 e):=by
 have D:=dist_pos.mpr H
 have A:=kernel_nonneg 5 P c HP
 have B:=kernel_nonneg 5 P e HP
 have T:=dist_triangle c P.2 e
 rw [dist_comm c P.2] at T
 by_cases C:dist c e/2≤dist P.2 c
 · calc
   _≤(1/dist c e)^5*Kraw 5 P.1 P.2 e:=mul_le_mul_of_nonneg_right (kernel_far P HP c _ D C) B
   _≤_:=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
 · have E:dist c e/2≤dist P.2 e:=by linarith
   calc
    _≤Kraw 5 P.1 P.2 c*(1/dist c e)^5:=mul_le_mul_of_nonneg_left (kernel_far P HP e _ D E) A
    _≤_:=by rw [mul_comm];exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
lemma positive_height:∀ᵐP:Point 4 ∂halfSpace 4,0<P.1:=Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
theorem actual_four_L1{a b c e:E4}(H:Sep a b c e):Integrable (density4 a b c e) (halfSpace 4):=by
 have T:=(((full_integrable D445 H.ab H.bc H.ac).add (full_integrable D445 H.ab H.be H.ae)).const_mul ((1/dist c e)^5))
 apply T.mono' (by unfold density4 Kraw;fun_prop)
 filter_upwards [positive_height] with P HP
 have A:0≤density4 a b c e P:=by unfold density4 Kraw;positivity
 rw [Real.norm_of_nonneg A]
 have Q:0≤P.1^(-(5:ℝ))*Kraw 4 P.1 P.2 a*Kraw 4 P.1 P.2 b:=by unfold Kraw;positivity
 have E:=mul_le_mul_of_nonneg_left (far_pair P HP H.ce) Q
 unfold fullDensity D445 Data.a Data.b Data.c
 norm_num
 unfold density4
 convert E using 1 <;> norm_num [Real.rpow_neg_eq_inv_rpow] <;> ring
/-- Historical true regular scalar response for m²=32, incoming source K5a K5b.
No arbitrary Green inverse or boundary-contact assertion. -/
def regular(a b:E4)(P:Point 4):ℝ:=Kraw 4 P.1 P.2 a*Kraw 4 P.1 P.2 b/(64*dist a b^2)
def spinSource(a b:E4)(β:Dual)(w:V):ℂ:= -((sourceC 5)^2:ℂ)*β (B (a-b) *ᵥ w)
def localExchange(g h:ℝ)(a b c e:E4)(β δ:Dual)(w v:V)(P:Point 4):ℂ:=
 (g*h*P.1^(-(5:ℝ)):ℝ)*spinSource a b β w*(regular a b P:ℂ)*row 5 P.1 (P.2-c) δ (col 5 P.1 (P.2-e) v)
def pref(g h:ℝ)(a b c e:E4)(β δ:Dual)(w v:V):ℂ:=
 (g*h/(64*dist a b^2):ℝ)*spinSource a b β w*spinSource c e δ v
lemma actual_density(g h:ℝ)(a b c e:E4)(β δ:Dual)(w v:V)(hδ:∀χ:V,δ (Γ 0*ᵥχ)=δ χ)(hv:Γ 0*ᵥv= -v)(P:Point 4)(HP:0<P.1):
 localExchange g h a b c e β δ w v P=pref g h a b c e β δ w v*(density4 a b c e P:ℂ):=by
 unfold localExchange pref regular density4
 rw [actual_fermion_pair 5 P.1 HP P.2 c e δ v hδ hv]
 unfold spinSource;push_cast;ring
theorem actual_inner_pair(a b:E4)(β:Dual)(w:V)(hβ:∀χ:V,β (Γ 0*ᵥχ)=β χ)(hw:Γ 0*ᵥw= -w)(P:Point 4)(HP:0<P.1):
 row 5 P.1 (P.2-a) β (col 5 P.1 (P.2-b) w)=spinSource a b β w*(Kraw 5 P.1 P.2 a*Kraw 5 P.1 P.2 b:ℝ):=by rw [actual_fermion_pair 5 P.1 HP P.2 a b β w hβ hw];unfold spinSource;ring

theorem actual_exchange(g h:ℝ){a b c e:E4}(H:Sep a b c e)(β δ:Dual)(w v:V)(hδ:∀χ:V,δ (Γ 0*ᵥχ)=δ χ)(hv:Γ 0*ᵥv= -v):
 Integrable (localExchange g h a b c e β δ w v) (halfSpace 4) ∧
 (∫P,localExchange g h a b c e β δ w v P ∂halfSpace 4)=pref g h a b c e β δ w v*((∫P,density4 a b c e P ∂halfSpace 4):ℝ):=by
 have E:localExchange g h a b c e β δ w v=ᵐ[halfSpace 4] (fun P=>pref g h a b c e β δ w v*(density4 a b c e P:ℂ)):=by
   filter_upwards [positive_height] with P HP
   exact actual_density g h a b c e β δ w v hδ hv P HP
 refine ⟨((actual_four_L1 H).ofReal.const_mul _).congr E.symm,?_⟩
 rw [integral_congr_ae E,integral_const_mul]
 congr 1
 exact integral_ofReal (𝕜:=ℂ)
#print axioms actual_four_L1
#print axioms actual_inner_pair
#print axioms actual_exchange
end AdS5CFT4.Protected.DilatinoExchange
