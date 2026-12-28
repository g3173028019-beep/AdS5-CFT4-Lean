import AdS5CFT4.Protected.GravitinoFrameConnection
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-! Literal zero-boundary-momentum radial vector-spinor profile,
with covariant orthonormal vector components rather than
coordinate components. The original vector Levi-Civita transport
has been retained in radialJet. Standard response branch is
selected only afterwards. -/
noncomputable section
namespace AdS5CFT4.Protected.Gravitino
open AdS5CFT4.SUSY.IIBSpin Matrix Finset Complex Real
open scoped BigOperators
def radialVector(d:ℝ)(v:VectorSpin)(z:ℝ):VectorSpin:=fun a=>(z^d:ℝ) • v a
lemma physical_wave_derivative(d:ℝ)(v:VectorSpin)(a:I){z:ℝ}(hz:0<z):
 HasDerivAt (fun t=>radialVector d v t a) ((d*z^(d-1):ℝ) • v a) z:=
 (Real.hasDerivAt_rpow_const (Or.inl hz.ne')).smul_const (v a)
def radialCoord(d:ℝ)(v:VectorSpin)(z:ℝ)(b c:I):V4:=
 if b=rid then deriv (fun t=>radialVector d v t c) z else 0
def physicalJet(L d:ℝ)(v:VectorSpin)(z:ℝ)(b c:I):V4:=
 ((z/L:ℝ):ℂ) • (radialCoord d v z b c+conn z b *ᵥradialVector d v z c-
 vectorConn z b c (radialVector d v z))
lemma radialCoord_read(d:ℝ)(v:VectorSpin){z:ℝ}(hz:0<z)(b c:I):
 radialCoord d v z b c=if b=rid then (d*z^(d-1):ℝ) • v c else 0:=by
 unfold radialCoord
 rw [(physical_wave_derivative d v c hz).deriv]
lemma radial_trace(d:ℝ)(v:VectorSpin)(z:ℝ)(hT:gammaTrace v=0):
 gammaTrace (radialVector d v z)=0:=by
 unfold gammaTrace radialVector
 simp_rw [Matrix.mulVec_smul,←smul_sum,show (∑c:I,ga c *ᵥv c)=gammaTrace v from rfl,hT,smul_zero]
lemma radial_zero(d:ℝ)(v:VectorSpin)(z:ℝ)(hR:v rid=0):radialVector d v z rid=0:=by simp [radialVector,hR]
lemma radialCoord_trace(d:ℝ)(v:VectorSpin){z:ℝ}(hz:0<z)(b:I)(hT:gammaTrace v=0):
 gammaTrace (radialCoord d v z b)=0:=by
 unfold gammaTrace
 simp_rw [radialCoord_read d v hz]
 by_cases h:b=rid
 · simp only [h,if_true]
   simp_rw [Matrix.mulVec_smul,←smul_sum,show (∑c:I,ga c *ᵥv c)=gammaTrace v from rfl,hT,smul_zero]
 · simp [h]
theorem actual_trace_jet(L d:ℝ)(v:VectorSpin){z:ℝ}(hz:0<z)(hT:gammaTrace v=0)(b:I):
 gammaTrace (physicalJet L d v z b)=0:=by
 unfold gammaTrace physicalJet
 simp_rw [Matrix.mulVec_smul,←smul_sum]
 have E(c:I):ga c *ᵥ(radialCoord d v z b c+conn z b *ᵥradialVector d v z c-vectorConn z b c (radialVector d v z))=
   ga c *ᵥ radialCoord d v z b c+
   ga c *ᵥ (conn z b *ᵥradialVector d v z c-vectorConn z b c (radialVector d v z)):=by
   simp [Matrix.mulVec_add,Matrix.mulVec_sub] <;>module
 simp_rw [E,sum_add_distrib,show (∑c:I,ga c *ᵥradialCoord d v z b c)=gammaTrace (radialCoord d v z b) from rfl]
 rw [radialCoord_trace d v hz b hT,trace_connection,radial_trace d v z hT,Matrix.mulVec_zero,add_zero,smul_zero]
theorem actual_div_jet(L d:ℝ)(v:VectorSpin){z:ℝ}(hz:0<z)(hT:gammaTrace v=0)(hR:v rid=0):
 covDiv (physicalJet L d v z)=0:=by
 unfold covDiv physicalJet
 have E(b:I):(η b:ℂ) • (((z/L:ℝ):ℂ) •
   (radialCoord d v z b b+conn z b *ᵥradialVector d v z b-vectorConn z b b (radialVector d v z)))=
   ((z/L:ℝ):ℂ) • ((η b:ℂ) • radialCoord d v z b b+(η b:ℂ) • (conn z b *ᵥradialVector d v z b)-
       (η b:ℂ) • vectorConn z b b (radialVector d v z)):=by module
 simp_rw [E,←smul_sum,sum_sub_distrib,sum_add_distrib]
 rw [spin_div_connection z (radialVector d v z) (radial_zero d v z hR) (radial_trace d v z hT)]
 have D(b:I):radialCoord d v z b b=0:=by rw [radialCoord_read d v hz];by_cases h:b=rid <;>simp [h,hR]
 have F(b:I):vectorConn z b b (radialVector d v z)=0:=by
   rw [vectorConn_formula,radial_zero d v z hR,smul_zero,zero_sub]
   by_cases h:b=rid
   · subst b;rw [radial_zero d v z hR,smul_zero,neg_zero]
   · simp [de,h]
 simp_rw [D,F,smul_zero,Finset.sum_const_zero,add_zero,sub_zero] <;>simp
theorem actual_vector_dirac(L d:ℝ)(v:VectorSpin){z:ℝ}(hz:0<z)
 (hT:gammaTrace v=0)(hR:v rid=0)(a:I):
 diracVector (physicalJet L d v z) a=
 ((z/L:ℝ):ℂ) • (rGamma *ᵥ((d*z^(d-1):ℝ) • v a)+(-2/(z:ℂ)) • (rGamma *ᵥradialVector d v z a)):=by
 unfold diracVector physicalJet
 simp_rw [Matrix.mulVec_smul,←smul_sum,Matrix.mulVec_sub,Matrix.mulVec_add,sum_sub_distrib,sum_add_distrib]
 rw [vector_conn_dirac z a (radialVector d v z) (radial_zero d v z hR) (radial_trace d v z hT),sub_zero]
 have A:(∑b:I,ga b *ᵥradialCoord d v z b a)=rGamma *ᵥ((d*z^(d-1):ℝ) • v a):=by
   rw [sum_eq_single rid]
   · rw [radialCoord_read d v hz,if_pos rfl];rfl
   · intro b hb h;rw [radialCoord_read d v hz,if_neg h,Matrix.mulVec_zero]
   · simp
 have B:(∑b:I,ga b *ᵥ(conn z b *ᵥradialVector d v z a))=(-2/(z:ℂ)) • (rGamma *ᵥradialVector d v z a):=by
   simp_rw [Matrix.mulVec_mulVec]
   rw [←Matrix.sum_mulVec,spin_dirac_connection,Matrix.smul_mulVec]
 rw [A,B,Matrix.mulVec_smul]
theorem actual_radial_RS{L z:ℝ}(hL:0<L)(hz:0<z)(m d s:ℝ)(v:VectorSpin)
 (hT:gammaTrace v=0)(hR:v rid=0)(eig:∀a:I,rGamma *ᵥv a=s • v a)(a:I):
 fiveRS (m:ℂ) a (radialVector d v z) (physicalJet L d v z)=
 (η a:ℂ) • ((z^d*((d-2)*s/L-m):ℝ) • v a):=by
 rw [transverse_RS (m:ℂ) _ _ _ (radial_trace d v z hT) (actual_trace_jet L d v hz hT) (actual_div_jet L d v hz hT hR),
   actual_vector_dirac L d v hz hT hR]
 unfold radialVector
 simp_rw [Matrix.mulVec_smul,eig]
 simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
 push_cast
 have H:z*z^(d-1)=z^d:=by
   calc _=z^(1:ℝ)*z^(d-1):=by rw [Real.rpow_one]
        _=_:=by rw [←Real.rpow_add hz];congr 1;ring
 have HC:(z:ℂ)*(z^(d-1):ℝ)=(z^d:ℝ):=by exact_mod_cast H
 ext i
 simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
 have L0:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
 have Z0:(z:ℂ)≠0:=by exact_mod_cast hz.ne'
 
 field_simp [L0,Z0]
 linear_combination (L:ℂ)*(v a i)*(η a:ℂ)*(d:ℂ)*(s:ℂ)*HC
end AdS5CFT4.Protected.Gravitino
#print axioms AdS5CFT4.Protected.Gravitino.actual_trace_jet
#print axioms AdS5CFT4.Protected.Gravitino.actual_div_jet
#print axioms AdS5CFT4.Protected.Gravitino.actual_radial_RS
