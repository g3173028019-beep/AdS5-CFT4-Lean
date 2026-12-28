import AdS5CFT4.Protected.BFWeightedRadial

/-! Exact weighted shifted resolvent integral from translation and
reflection of ordinary Lebesgue measure, retaining the squared
transverse center. No Gaussian numerator is dropped. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange.BFWeighted
open Real MeasureTheory Set Filter Finset

lemma linear_radial_L1(M:ℝ)(hM:0<M)(i:I):Integrable (fun y:V=>y i*radial 5 M y):=by
 apply ((coordinate_moment_L1 M hM i).add (radial5_L1 M hM)).mono' (by unfold radial;fun_prop)
 filter_upwards with y
 rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤radial 5 M y by unfold radial;positivity)]
 have H:|y i|≤(y i)^2+1:=by nlinarith [sq_abs (y i),sq_nonneg (|y i|-1/2)]
 have E:=mul_le_mul_of_nonneg_right H (show 0≤radial 5 M y by unfold radial;positivity)
 rw [add_mul,one_mul] at E
 exact E

lemma odd_radial(M:ℝ)(i:I):(∫y:V,y i*radial 5 M y)=0:=by
 have E:=integral_neg_eq_self (fun y:V=>y i*radial 5 M y) volume
 have H(y:V):(-y) i*radial 5 M (-y)=-(y i*radial 5 M y):=by unfold radial;simp [PiLp.neg_apply]
 simp_rw [H,integral_neg] at E
 linarith

def shifted(d M:ℝ)(p y:V):ℝ:=(dist y p^2+M)^(-d)

lemma coordinate_shift_read(M:ℝ)(p y:V)(i:I):
 (y+p) i^2*shifted 5 M p (y+p)=y i^2*radial 5 M y+(2*p i)*(y i*radial 5 M y)+(p i)^2*radial 5 M y:=by
 unfold shifted radial
 rw [dist_eq_norm,add_sub_cancel_right,PiLp.add_apply]
 ring

lemma coordinate_shift_L1(M:ℝ)(hM:0<M)(p:V)(i:I):Integrable (fun y:V=>y i^2*shifted 5 M p y):=by
 have H:Integrable (fun y:V=>(y+p) i^2*shifted 5 M p (y+p)):=by
  apply (((coordinate_moment_L1 M hM i).add ((linear_radial_L1 M hM i).const_mul (2*p i))).add ((radial5_L1 M hM).const_mul ((p i)^2))).congr
  exact Eventually.of_forall (fun y=>(coordinate_shift_read M p y i).symm)
 have E:=H.comp_add_right (-p)
 simpa [add_assoc] using E

theorem shifted_coordinate(M:ℝ)(hM:0<M)(p:V)(i:I):
 (∫y:V,y i^2*shifted 5 M p y)=π^3/(48*M)+(p i)^2*π^3/(24*M^2):=by
 rw [←integral_add_right_eq_self (μ:=volume) (fun y:V=>y i^2*shifted 5 M p y) p]
 simp_rw [coordinate_shift_read]
 have A:Integrable (fun y:V=>2*p i*(y i*radial 5 M y)):=(linear_radial_L1 M hM i).const_mul _
 have B:Integrable (fun y:V=>(p i)^2*radial 5 M y):=(radial5_L1 M hM).const_mul _
 have C:Integrable (fun y:V=>y i^2*radial 5 M y+2*p i*(y i*radial 5 M y)):=(coordinate_moment_L1 M hM i).add A
 rw [integral_add C B,integral_add (coordinate_moment_L1 M hM i) A,integral_const_mul,integral_const_mul,odd_radial,coordinate_moment M hM,mass5 M hM]
 ring

theorem shifted_rho_moment(M:ℝ)(hM:0<M)(p:V):
 (∫y:V,rho y*shifted 5 M p y)=π^3/(24*M)+rho p*π^3/(24*M^2):=by
 unfold rho;simp_rw [sum_mul]
 rw [integral_finsetSum _ (fun i _=>coordinate_shift_L1 M hM p (index 0 (Sum.inl i)))]
 simp_rw [shifted_coordinate M hM,show ∀a:ℝ,a*π^3/(24*M^2)=a*(π^3/(24*M^2)) by intro a;ring,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←sum_mul]
 norm_num [aux]
 ring

#print axioms odd_radial
#print axioms shifted_coordinate
#print axioms shifted_rho_moment
end AdS5CFT4.Protected.Witten.MixedExchange.BFWeighted
