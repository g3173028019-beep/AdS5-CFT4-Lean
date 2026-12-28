import AdS5CFT4.Protected.FermionAdjointPolarizedCubic
/-! Bind the actual measured full-polarization cubic exterior
correlator to the independently verified original Weyl inversion.
Both spinor arguments are transported in their genuine two-spinor
carriers; this is not a guessed conformal weight of the trace. -/
noncomputable section
namespace AdS5CFT4.Protected.FermionTrace
open AdS5CFT4.Protected.Gaugino AdS5CFT4.Protected.Gaugino.WeylInversion Matrix Complex
open scoped Matrix ComplexConjugate

lemma actual_spin_comp(A B:Matrix Bool Bool ℂ)(v:Spinor):
 mix (A*B) v=mix A (mix B v):=by
 funext s
 unfold mix
 simp [Matrix.mul_apply,Fintype.sum_bool]
 ring

lemma actual_spin_scale(c:ℂ)(A:Matrix Bool Bool ℂ)(v:Spinor):
 mix (c • A) v=c • mix A v:=by
 funext s
 simp [mix,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
 ring

lemma actual_pair_scale(u v:Spinor)(c:ℂ):
 spinPair u (c • v)=c*spinPair u v:=by
 simp [spinPair,Pi.smul_apply,smul_eq_mul]
 ring

lemma actual_pair_adjoint(A:Matrix Bool Bool ℂ)(u v:Spinor):
 spinPair u (mix A v)=spinPair (mix Aᴴ u) v:=by
 simp [spinPair,mix,Matrix.conjTranspose_apply,Complex.star_def,map_add,map_mul]
 ring

def cubicResponse(N:ℕ)(M:Matrix Bool Bool ℂ)(u v:Spinor):Fock N:=
 polarizedBra N u (polarizedTrace N (mix M v))
lemma response_read(N:ℕ)(M:Matrix Bool Bool ℂ)(u v:Spinor):
 cubicResponse N M u v=(3*(N:ℂ)*((N:ℂ)^2-1)*spinPair u (mix M v)^3) • (1:Fock N):=
 actual_polarized_trace N u (mix M v)

/-- Exact full-polarization, original free position readout after
actual inversion of both separated points. The cube of the signed
physical Weyl factor and the chiral transport are both required. -/
theorem actual_cubic_inversion(N:ℕ)(x y:Fin 4→ℝ)(u v:Spinor)
 (hx:radiusSq x≠0)(hy:radiusSq y≠0)(hd:radiusSq (x-y)≠0):
 cubicResponse N (P (inv x-inv y)) u v=
 (-((radiusSq x:ℂ)*(radiusSq y:ℂ))^3) •
 cubicResponse N (P (x-y))ᴴ (mix (n x)ᴴ u) (mix (n y) v):=by
 rw [response_read,response_read,actual_spinor_inversion x y hx hy hd,
   actual_spin_scale,actual_pair_scale,actual_spin_comp,actual_spin_comp,actual_pair_adjoint,smul_smul]
 apply congrArg (fun c:ℂ=>c • (1:Fock N))
 ring

/-- The matrix numerator stripped of its actual positive radius is
unitary in the two chiral carriers. -/
def unitSpin(x:Fin 4→ℝ):Matrix Bool Bool ℂ:=((Real.sqrt (radiusSq x):ℝ):ℂ)⁻¹ • n x
lemma unitSpin_isometry(x:Fin 4→ℝ)(hx:0<radiusSq x):
 (unitSpin x)ᴴ*unitSpin x=1:=by
 unfold unitSpin
 rw [conjTranspose_smul,smul_mul_assoc,mul_smul_comm,spin_right,smul_smul,smul_smul]
 have H:((Real.sqrt (radiusSq x):ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.mpr hx).ne'
 have E:((Real.sqrt (radiusSq x):ℝ):ℂ)^2=(radiusSq x:ℂ):=by exact_mod_cast Real.sq_sqrt hx.le
 simp only [Complex.star_def,map_inv₀,Complex.conj_ofReal]
 rw [←E,show ((Real.sqrt (radiusSq x):ℝ):ℂ)^2= ((Real.sqrt (radiusSq x):ℝ):ℂ)*((Real.sqrt (radiusSq x):ℝ):ℂ) by ring]
 have C:((Real.sqrt (radiusSq x):ℝ):ℂ)⁻¹ * (((Real.sqrt (radiusSq x):ℝ):ℂ)⁻¹ * (((Real.sqrt (radiusSq x):ℝ):ℂ)*((Real.sqrt (radiusSq x):ℝ):ℂ)))=1:=by field_simp [H]
 rw [mul_assoc,C,one_smul]

lemma n_radial(x:Fin 4→ℝ)(hx:0<radiusSq x):
 n x=((Real.sqrt (radiusSq x):ℝ):ℂ) • unitSpin x:=by
 unfold unitSpin
 rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr hx).ne'),one_smul]

lemma response_rescale(N:ℕ)(M:Matrix Bool Bool ℂ)(u v:Spinor)(a b:ℂ):
 cubicResponse N M (a • u) (b • v)=(conj a*b)^3 • cubicResponse N M u v:=by
 rw [response_read,response_read,smul_smul]
 apply congrArg (fun c:ℂ=>c • (1:Fock N))
 simp [spinPair,mix,Pi.smul_apply,smul_eq_mul,map_mul]
 ring

/-- Actual normalized spinor transport exposes the radial weight
|x|⁹ |y|⁹, corresponding to the free dimension 9/2 at each end. -/
theorem normalized_cubic_inversion(N:ℕ)(x y:Fin 4→ℝ)(u v:Spinor)
 (hx:0<radiusSq x)(hy:0<radiusSq y)(hd:radiusSq (x-y)≠0):
 cubicResponse N (P (inv x-inv y)) u v=
 (-((Real.sqrt (radiusSq x):ℝ):ℂ)^9*((Real.sqrt (radiusSq y):ℝ):ℂ)^9) •
 cubicResponse N (P (x-y))ᴴ (mix (unitSpin x)ᴴ u) (mix (unitSpin y) v):=by
 rw [actual_cubic_inversion N x y u v hx.ne' hy.ne' hd,n_radial x hx,n_radial y hy,
     conjTranspose_smul,actual_spin_scale,actual_spin_scale,response_rescale,smul_smul]
 simp only [Complex.star_def,Complex.conj_ofReal]
 have E:((Real.sqrt (radiusSq x):ℝ):ℂ)^2=(radiusSq x:ℂ):=by exact_mod_cast Real.sq_sqrt hx.le
 have F:((Real.sqrt (radiusSq y):ℝ):ℂ)^2=(radiusSq y:ℂ):=by exact_mod_cast Real.sq_sqrt hy.le
 rw [←E,←F]
 apply congrArg (fun a:ℂ=>a • cubicResponse N (P (x-y))ᴴ (mix (unitSpin x)ᴴ u) (mix (unitSpin y) v))
 ring

#print axioms normalized_cubic_inversion
#print axioms actual_cubic_inversion
#print axioms unitSpin_isometry
end AdS5CFT4.Protected.FermionTrace
