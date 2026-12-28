import AdS5CFT4.Protected.ScalarKLDensity
import AdS5CFT4.SUSY.Lorentz
noncomputable section
namespace AdS5CFT4.Protected.VectorKL
open Real Set MeasureTheory
open AdS5CFT4.Protected.ScalarKL
local instance : SFinite posMeasure:=by unfold posMeasure;infer_instance

def wr(Q d:ℝ)(j:ℕ)(u μ:ℝ):ℝ:=u^j*raw Q d u μ
def outer(Q d:ℝ)(j:ℕ)(u:ℝ):ℝ:=u^j*(Real.exp (-(Q/4)*u)*u^(d-1)*Real.Gamma (d-1))
lemma inner(Q d:ℝ)(j:ℕ)(u:ℝ)(hd:1<d)(hu:0<u):
 (∫μ:ℝ in Ioi 0,wr Q d j u μ)=outer Q d j u:=by
 unfold wr outer;rw [integral_const_mul,inner_mass Q d u hd hu]
lemma outer_eq(Q d:ℝ)(j:ℕ)(hQ:0<Q)(hd:1<d):
 (∫u:ℝ in Ioi 0,outer Q d j u)=(4/Q)^(d+j)*Real.Gamma (d+j)*Real.Gamma (d-1):=by
 have E:(∫u:ℝ in Ioi 0,outer Q d j u)=Real.Gamma (d-1)*(∫u:ℝ in Ioi 0,u^(d+j-1)*Real.exp (-((Q/4)*u))):=by
   rw [←integral_const_mul];apply integral_congr_ae
   filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with u hu
   have H:0<u:=hu
   rw [show d+(j:ℝ)-1=d-1+(j:ℝ) by ring,Real.rpow_add_natCast H.ne']
   unfold outer;ring_nf
 rw [E,Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith [Nat.cast_nonneg (α:=ℝ) j]:0<d+j) (by positivity:0<Q/4),show 1/(Q/4)=4/Q by ring];ring
lemma wr_pos(Q d:ℝ)(j:ℕ)(u μ:ℝ)(hu:0≤u)(hμ:0≤μ):0≤wr Q d j u μ:=mul_nonneg (pow_nonneg hu _) (raw_nonneg Q d u μ hμ)
theorem wr_integrable(Q d:ℝ)(j:ℕ)(hQ:0<Q)(hd:1<d):Integrable (Function.uncurry (wr Q d j)) (posMeasure.prod posMeasure):=by
 apply (integrable_prod_iff (by apply Measurable.aestronglyMeasurable;unfold Function.uncurry wr raw inverseHeat;fun_prop)).2
 constructor
 · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with u hu
   apply Integrable.of_integral_ne_zero
   change (∫μ:ℝ in Ioi 0,wr Q d j u μ)≠0
   rw [inner Q d j u hd hu]
   unfold outer
   have huu : 0<u:=hu
   have dd : 0<d-1:=by linarith
   positivity
 · have K:Integrable (outer Q d j) posMeasure:=by
     apply Integrable.of_integral_ne_zero
     change (∫u in Ioi 0,outer Q d j u)≠0
     rw [outer_eq Q d j hQ hd];positivity [Nat.cast_nonneg (α:=ℝ) j,show 0<d+(j:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) j],show 0<d-1 by linarith]
   refine K.congr ?_
   filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with u hu
   change outer Q d j u=∫μ:ℝ in Ioi 0,‖wr Q d j u μ‖
   rw [←inner Q d j u hd hu];apply integral_congr_ae
   filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with μ hm
   exact (Real.norm_of_nonneg (wr_pos Q d j u μ hu.le hm.le)).symm

def moment(Q d:ℝ)(j:ℕ)(μ:ℝ):ℝ:=rhoFactor d/(16*π^2)*(∫u:ℝ in Ioi 0,wr Q d j u μ)
lemma momentL1(Q d:ℝ)(j:ℕ)(hQ:0<Q)(hd:1<d):Integrable (moment Q d j) posMeasure:= (wr_integrable Q d j hQ hd).integral_prod_right.const_mul _
lemma moment_read(Q d:ℝ)(j:ℕ)(μ:ℝ):moment Q d j μ=density d μ*(1/(16*π^2))*(∫u:ℝ in Ioi 0,u^j*inverseHeat Q μ u):=by
 unfold moment density
 have E(u:ℝ):wr Q d j u μ=μ^(d-2)*(u^j*inverseHeat Q μ u):=by unfold wr raw;ring
 simp_rw [E,integral_const_mul];ring
theorem moment_total(Q d:ℝ)(j:ℕ)(hQ:0<Q)(hd:1<d):
 (∫μ:ℝ in Ioi 0,moment Q d j μ)=Q^(-d)*(4/Q)^j*Real.Gamma (d+j)/Real.Gamma d:=by
 unfold moment;rw [integral_const_mul]
 have SW:(∫μ:ℝ in Ioi 0,∫u:ℝ in Ioi 0,wr Q d j u μ)=(∫u:ℝ in Ioi 0,∫μ:ℝ in Ioi 0,wr Q d j u μ):=(integral_integral_swap (wr_integrable Q d j hQ hd)).symm
 rw [SW]
 have E:(∫u:ℝ in Ioi 0,∫μ:ℝ in Ioi 0,wr Q d j u μ)=∫u:ℝ in Ioi 0,outer Q d j u:=by
   apply integral_congr_ae
   filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with u hu
   exact inner Q d j u hd hu
 rw [E,outer_eq Q d j hQ hd]
 unfold rhoFactor
 rw [Real.rpow_add_natCast (by positivity:4/Q≠0),Real.div_rpow (by norm_num:0≤(4:ℝ)) hQ.le,Real.rpow_neg hQ.le]
 field_simp [(Gamma_pos_of_pos (by linarith:0<d)).ne',(Gamma_pos_of_pos (by linarith:0<d-1)).ne',pi_ne_zero,(rpow_pos_of_pos (by norm_num:0<(4:ℝ)) d).ne',(rpow_pos_of_pos hQ d).ne'] <;>ring
lemma total0(Q d:ℝ)(hQ:0<Q)(hd:1<d):(∫μ:ℝ in Ioi 0,moment Q d 0 μ)=Q^(-d):=by
 rw [moment_total Q d 0 hQ hd];simp [(Gamma_pos_of_pos (by linarith:0<d)).ne']
lemma total1(Q d:ℝ)(hQ:0<Q)(hd:1<d):(∫μ:ℝ in Ioi 0,moment Q d 1 μ)=4*d/Q*Q^(-d):=by
 rw [moment_total Q d 1 hQ hd];simp only [Nat.cast_one,pow_one,Real.Gamma_add_one (show d≠0 by linarith)]
 field_simp [hQ.ne',(Gamma_pos_of_pos (by linarith:0<d)).ne'] <;>ring
lemma total2(Q d:ℝ)(hQ:0<Q)(hd:1<d):(∫μ:ℝ in Ioi 0,moment Q d 2 μ)=16*d*(d+1)/Q^2*Q^(-d):=by
 rw [moment_total Q d 2 hQ hd];norm_num only [Nat.cast_ofNat]
 rw [show d+2=(d+1)+1 by ring,Real.Gamma_add_one (show d+1≠0 by linarith),Real.Gamma_add_one (show d≠0 by linarith)]
 field_simp [hQ.ne',(Gamma_pos_of_pos (by linarith:0<d)).ne'] <;>ring
lemma mass_shift(d μ:ℝ)(hd:1<d)(hμ:0<μ):μ*density d μ=4*d*(d-1)*density (d+1) μ:=by
 unfold density rhoFactor
 rw [Real.rpow_add_one (by norm_num: (4:ℝ)≠0),Real.Gamma_add_one (show d≠0 by linarith),show d+1-1=d by ring,show d+1-2=d-2+1 by ring,Real.rpow_add_one hμ.ne']
 have G:Real.Gamma d=(d-1)*Real.Gamma (d-1):=by
   have T:=Real.Gamma_add_one (show d-1≠0 by linarith)
   rwa [show d-1+1=d by ring] at T
 field_simp [(Gamma_pos_of_pos (by linarith:0<d)).ne',(Gamma_pos_of_pos (by linarith:0<d-1)).ne',show d≠0 by linarith,show d-1≠0 by linarith,(rpow_pos_of_pos (by norm_num:0<(4:ℝ)) d).ne'] <;> (try rw [G]) <;>ring

def beta(d:ℝ):ℝ:=(d-2)/d
def den(d:ℝ):ℝ:=4*(d^2-1)
def atom(Q d δ b c μ:ℝ):ℝ:=(δ*4*d*(d-1)/den d)*moment Q (d+1) 0 μ+((1+beta d)*δ/(2*den d))*moment Q d 1 μ-((1+beta d)*b*c/(4*den d))*moment Q d 2 μ
/-- δ=δij, b=(x−y)i, c=(x−y)j, Q=|x−y|². Actual tensor heat measure. -/
theorem separated_vector(Q d δ b c:ℝ)(hQ:0<Q)(hd:2≤d):
 (∫μ:ℝ in Ioi 0,atom Q d δ b c μ)=(δ-2*b*c/Q)*Q^(-(d+1)):=by
 unfold atom
 have L0:Integrable (moment Q (d+1) 0) posMeasure:=momentL1 Q (d+1) 0 hQ (by linarith)
 have L1:=momentL1 Q d 1 hQ (by linarith)
 have L2:=momentL1 Q d 2 hQ (by linarith)
 have K1:=L0.const_mul (δ*4*d*(d-1)/den d)
 have K2:=L1.const_mul ((1+beta d)*δ/(2*den d))
 have K3:=L2.const_mul ((1+beta d)*b*c/(4*den d))
 have E1:=integral_sub (K1.add K2) K3
 have E2:=integral_add K1 K2
 simp only [Pi.add_apply] at E1
 unfold posMeasure at E1 E2
 rw [E1,E2]
 simp only [integral_const_mul]
 rw [total0 Q (d+1) hQ (by linarith),total1 Q d hQ (by linarith),total2 Q d hQ (by linarith)]
 have E:Q^(-(d+1))=Q^(-d)/Q:=by rw [show -(d+1)= -d-1 by ring,Real.rpow_sub_one hQ.ne']
 rw [E];unfold beta den
 have H:d^2-1≠0:=by nlinarith
 field_simp [hQ.ne',show d≠0 by linarith,H] <;>ring
/-- Each physical local heat Hessian coefficient. -/
theorem actual_heat_hessian(Q μ u b c δ:ℝ):
 HasDerivAt (fun t:ℝ=> -(u/2)*(b+δ*t)*inverseHeat (Q+2*c*t+t^2) μ u) ((u^2*b*c/4-u*δ/2)*inverseHeat Q μ u) 0:=by
 have H:HasDerivAt (fun t:ℝ=> -μ/u-(Q+2*c*t+t^2)*u/4) (-(c*u/2)) 0:=by
   convert (((hasDerivAt_id (0:ℝ)).const_mul (2*c)).const_add Q).add ((hasDerivAt_id (0:ℝ)).pow 2) |>.mul_const (-u/4) |>.const_add (-μ/u) using 1 <;> (try funext t) <;>simp <;>ring
 have B:=(((hasDerivAt_id (0:ℝ)).const_mul δ).const_add b).const_mul (-(u/2))
 convert B.mul H.exp using 1 <;> (try funext t) <;>simp [inverseHeat] <;>ring
/-- Canonical positive density and longitudinal/transverse ratio. -/
def rhoV(d μ:ℝ):ℝ:=density d μ/den d
lemma positive_weights(d μ:ℝ)(hd:2≤d)(hμ:0<μ):0<rhoV d μ ∧ 0≤beta d ∧ (beta d=0↔d=2):=by
 have H:0<d^2-1:=by nlinarith
 refine ⟨div_pos (density_pos d μ (by linarith) hμ) (by unfold den;positivity),div_nonneg (by linarith) (by linarith),?_⟩
 unfold beta;rw [div_eq_zero_iff];simp [show d≠0 by linarith,sub_eq_zero]
open AdS5CFT4.SUSY
def sp(p:FourMomentum):ℝ:=p.x^2+p.y^2+p.z^2
def vsp(v:FourMomentum):ℝ:=sp v
def dot3(p v:FourMomentum):ℝ:=p.x*v.x+p.y*v.y+p.z*v.z
def dot4(p v:FourMomentum):ℝ:= -p.E*v.E+dot3 p v
def trans(p v:FourMomentum):ℝ:=(-p.square)*v.square+dot4 p v^2
lemma trans_nonneg(p v:FourMomentum)(hs:p.square<0):0≤trans p v:=by
 have H:0≤sp p:=by unfold sp;positivity
 by_cases h:sp p=0
 · have a:p.x=0:=by unfold sp at h;nlinarith [sq_nonneg p.y,sq_nonneg p.z]
   have b:p.y=0:=by unfold sp at h;nlinarith [sq_nonneg p.x,sq_nonneg p.z]
   have c:p.z=0:=by unfold sp at h;nlinarith [sq_nonneg p.x,sq_nonneg p.y]
   unfold trans dot4 dot3 FourMomentum.square;rw [a,b,c];ring_nf;positivity
 · have hp:0<sp p:=lt_of_le_of_ne H (Ne.symm h)
   have E:sp p*trans p v=(sp p*v.E-p.E*dot3 p v)^2+(-p.square)*((p.x*v.y-p.y*v.x)^2+(p.x*v.z-p.z*v.x)^2+(p.y*v.z-p.z*v.y)^2):=by unfold trans sp dot4 dot3 FourMomentum.square;ring
   have P:0≤sp p*trans p v:=by rw [E];positivity [show 0< -p.square by linarith]
   exact nonneg_of_mul_nonneg_right P hp
theorem positive_spectral(p v:FourMomentum)(hs:p.square<0)(d:ℝ)(hd:2≤d):
 0≤rhoV d (-p.square)*(trans p v+beta d*dot4 p v^2):=by
 obtain ⟨H1,H2,H3⟩:=positive_weights d (-p.square) hd (by linarith)
 exact mul_nonneg H1.le (add_nonneg (trans_nonneg p v hs) (mul_nonneg H2 (sq_nonneg _)))
#print axioms moment_total
#print axioms separated_vector
#print axioms actual_heat_hessian
#print axioms positive_spectral
end AdS5CFT4.Protected.VectorKL
