import AdS5CFT4.SUSY.MarginalSpinScalarSeries
import AdS5CFT4.SUSY.MarginalDescendantInversion
/-! Physical source convention for the actual mixed external
scalar correlator (a,M,M,a). Literal four-point leg prefactors
under radial bra inversion, then the dimension-four marginal
Weyl factor on the unit cylinder, give r^(Δ_b−Δ_a) times the
projected DO radial series. The physical CFT OPE/Hilbert
decomposition is an input, not constructed nonperturbatively. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Complex MarginalDescendant
open scoped ComplexConjugate

def rawFourPref(a:ℝ)(v x y:Point):ℝ:=
 (distSq v y/dotSq y)^((a-4)/2)*(dotSq y/dotSq x)^((4-a)/2)/
 (dotSq v^((a+4)/2)*distSq x y^((a+4)/2))
def invertedFourPref(a:ℝ)(w v x:Point):ℝ:=
 crossQuad w v^((a-4)/2)*dotSq v^(-(a+4)/2)*crossQuad w x^(-(a+4)/2)
lemma distance_symm(x y:Point):distSq x y=distSq y x:=by
 unfold distSq dotSq
 apply Finset.sum_congr rfl;intro i _;ring

theorem actual_inverted_four_pref(a:ℝ)(w v x:Point)(hw:0<dotSq w)(hv:0<dotSq v)
    (hx:dotSq x=1)(Qv:0<crossQuad w v)(Qx:0<crossQuad w x):
 dotSq w^(-a)*rawFourPref a v x (invPoint w)=invertedFourPref a w v x:=by
 unfold rawFourPref invertedFourPref
 rw [distance_symm v _,distance_symm x _,actual_inv_distance w v hw,actual_inv_distance w x hw,
     actual_inv_dotSq w hw,hx,div_one]
 have F:crossQuad w v/dotSq w/(dotSq w)⁻¹=crossQuad w v:=by field_simp [hw.ne']
 rw [F,inv_rpow hw.le,div_rpow Qx.le hw.le,
     show -(a+4)/2= -((a+4)/2) by ring,Real.rpow_neg hv.le,Real.rpow_neg Qx.le]
 have K: -a+(a+4)/2=(4-a)/2:=by ring
 have A: dotSq w^(-a)*dotSq w^((a+4)/2)=dotSq w^((4-a)/2):=by rw [←Real.rpow_add hw,K]
 have X:dotSq w^(-a)*(dotSq w^((4-a)/2))⁻¹*dotSq w^((a+4)/2)=1:=by
   rw [mul_right_comm,A,mul_inv_cancel₀ (rpow_pos_of_pos hw _).ne']
 calc
   _=crossQuad w v^((a-4)/2)*(dotSq v^((a+4)/2))⁻¹*(crossQuad w x^((a+4)/2))⁻¹*
      (dotSq w^(-a)*(dotSq w^((4-a)/2))⁻¹*dotSq w^((a+4)/2)):=by
       field_simp [(rpow_pos_of_pos hv _).ne',(rpow_pos_of_pos Qx _).ne',
           (rpow_pos_of_pos hw _).ne'] <;>ring
   _=_:=by rw [X,mul_one]

lemma actual_inverted_pref_at_origin(a r:ℝ)(v x:Point)(hr:0<r)(hv:dotSq v=r^2):
 invertedFourPref a 0 v x=r^(-a-4):=by
 unfold invertedFourPref crossQuad
 rw [actual_quad_at_zero,actual_quad_at_zero,one_rpow,one_rpow,one_mul,mul_one,hv,
    ←Real.rpow_natCast,←Real.rpow_mul hr.le]
 congr 1
 norm_num;ring

theorem actual_cylinder_pref(a r:ℝ)(v x:Point)(hr:0<r)(hv:dotSq v=r^2):
 r^4*invertedFourPref a 0 v x=r^(-a):=by
 rw [actual_inverted_pref_at_origin a r v x hr hv,←Real.rpow_natCast,←Real.rpow_add hr]
 congr 1
 norm_num <;>ring

lemma actual_circle_cross_U(r θ:ℝ):
 Complex.normSq (circle r θ)=r^2:=by
 rw [circle,Complex.normSq_mul,Complex.normSq_ofReal,←Complex.sq_norm,cis_norm]
 ring
lemma actual_circle_cross_V(r θ:ℝ):
 Complex.normSq (1-circle r θ)=1+r^2-2*r*Real.cos θ:=by
 rw [Complex.normSq_apply]
 unfold circle cis
 rw [Complex.exp_mul_I,←Complex.ofReal_sin,←Complex.ofReal_cos]
 simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.mul_re,
   Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,
   Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,one_mul,zero_add,add_zero,sub_zero,zero_sub]
 nlinarith [Real.sin_sq_add_cos_sq θ,congrArg (fun u:ℝ=>r^2*u) (Real.sin_sq_add_cos_sq θ)]

def cylinderFamily(d:Packet)(r:ℝ):ℝ:=r^(-d.external)*projectedDO d r
theorem actual_cylinder_scalar_series(d:Packet){r:ℝ}(hr:0<r)(hr1:r<1):
 cylinderFamily d r=∑'n:ℕ,scalarCoeff d n*r^(d.dim+d.spin+2*n-d.external):=by
 obtain ⟨S,I⟩:=actual_scalar_series_read d hr hr1
 unfold cylinderFamily
 rw [I,←mul_assoc,←Real.rpow_add hr,←tsum_mul_left]
 apply tsum_congr;intro n;unfold scalarRad
 rw [←Real.rpow_natCast]
 calc _=scalarCoeff d n*(r^(-d.external+d.dim)*r^((2*n+d.spin:ℕ):ℝ)):=by ring
      _=_:=by rw [←Real.rpow_add hr];push_cast;congr 2;ring
#print axioms actual_inverted_four_pref
#print axioms actual_cylinder_pref
#print axioms actual_circle_cross_V
#print axioms actual_cylinder_scalar_series
end AdS5CFT4.SUSY.MarginalSpin
