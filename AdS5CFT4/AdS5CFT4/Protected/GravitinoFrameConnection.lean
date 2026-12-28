import AdS5CFT4.Protected.GravitinoTransverse
import AdS5CFT4.SUSY.SchurIIBKillingConnection
/-! Genuine Lorentz AdS5 vector-spinor coframe connection.
Reuse the independently verified torsion-free Lorentz Poincare
spin/Levi-Civita connection. Derive its metric-compatibility
with the vector Clifford trace and the vector-index transport,
rather than treating ψ_a as five uncoupled Dirac spinors. -/
noncomputable section
namespace AdS5CFT4.Protected.Gravitino
open AdS5CFT4.SUSY.IIBSpin Matrix Finset Complex
open scoped BigOperators
def vectorConn(z:ℝ)(b c:I)(v:VectorSpin):V4:=∑j:I,(omMixed z b j c:ℂ) • v j
theorem vectorConn_formula(z:ℝ)(b c:I)(v:VectorSpin):
 vectorConn z b c v=((η c*de b c/z:ℝ):ℂ) • v rid-((de c rid/z:ℝ):ℂ) • v b:=by
 fin_cases b <;>fin_cases c <;>
 simp [vectorConn,omMixed,om,de,η,rid,Fin.sum_univ_five,smul_sub,smul_smul] <;>module
def gammaVectorConn(z:ℝ)(b c:I):M:=∑j:I,(omMixed z b c j:ℂ) • ga j
lemma gammaVector_formula(z:ℝ)(b c:I):
 gammaVectorConn z b c=((de c rid/z:ℝ):ℂ) • gLower b-((de b c/z:ℝ):ℂ) • rGamma:=by
 fin_cases b <;>fin_cases c <;>
 simp [gammaVectorConn,omMixed,om,de,η,rid,gLower,rGamma,Fin.sum_univ_five,smul_sub,smul_smul] <;>module
lemma ga_r_anti(b:I)(h:b≠rid):ga b*rGamma= -(rGamma*ga b):=gamma_anticomm b h
lemma r_down_anti(b:I)(h:b≠rid):rGamma*gLower b= -(gLower b*rGamma):=by
 unfold rGamma
 exact ga_down_anti rid b (Ne.symm h)
lemma gamma_moving(z:ℝ)(b c:I):
 ga c*conn z b-conn z b*ga c=gammaVectorConn z b c:=by
 rw [gammaVector_formula]
 by_cases h:b=rid
 · subst b;rw [conn_radial, mul_zero,zero_mul,sub_zero]
   simp [de,lower_radial,eq_comm]
 rw [conn_boundary z b h,mul_smul_comm,smul_mul_assoc,←smul_sub]
 by_cases H:c=b
 · subst c
   have E:ga b*(gLower b*rGamma)=rGamma:=by rw [←mul_assoc,up_down,one_mul]
   have F:gLower b*rGamma*ga b= -rGamma:=by
     rw [mul_assoc,show rGamma*ga b= -(ga b*rGamma) by rw [ga_r_anti b h,neg_neg],mul_neg,←mul_assoc,down_up,one_mul]
   rw [E,F]
   simp [de,h]
   push_cast
   module
 by_cases P:c=rid
 · subst c
   have E:ga rid*(gLower b*rGamma)= -gLower b:=by
     change rGamma*(gLower b*rGamma)=_
     rw [←mul_assoc,r_down_anti b h,neg_mul,mul_assoc,r_square,mul_one]
   have F:(gLower b*rGamma)*ga rid=gLower b:=by
     change (gLower b*rGamma)*rGamma=_
     rw [mul_assoc,r_square,mul_one]
   rw [E,F];simp [de,h,Ne.symm h]
   push_cast
   module
 have E:ga c*(gLower b*rGamma)=(gLower b*rGamma)*ga c:=by
   rw [←mul_assoc,ga_down_anti c b H,neg_mul,mul_assoc,ga_r_anti c P,mul_neg,neg_neg,mul_assoc]
 rw [E,sub_self,smul_zero]
 simp [de,P,Ne.symm H]
/-- True metric compatibility: the vector spinor's gamma trace
uses the same physical spin connection on a traced spinor. -/
theorem trace_connection(z:ℝ)(b:I)(v:VectorSpin):
 (∑c:I,ga c *ᵥ(conn z b *ᵥv c-vectorConn z b c v))=
 conn z b *ᵥgammaTrace v:=by
 simp_rw [Matrix.mulVec_sub,sum_sub_distrib,Matrix.mulVec_mulVec]
 unfold vectorConn
 simp_rw [Matrix.mulVec_sum,Matrix.mulVec_smul]
 rw [show (∑c:I,∑j:I,(omMixed z b j c:ℂ) • (ga c *ᵥv j))=
   ∑j:I,∑c:I,(omMixed z b j c:ℂ) • (ga c *ᵥv j) by rw [sum_comm]]
 have E(j:I):(∑c:I,(omMixed z b j c:ℂ) • (ga c *ᵥv j))=gammaVectorConn z b j *ᵥv j:=by
   unfold gammaVectorConn
   simp_rw [Matrix.sum_mulVec,Matrix.smul_mulVec]
 simp_rw [E,←sum_sub_distrib,←Matrix.sub_mulVec,←gamma_moving]
 have F(c:I):ga c*conn z b-(ga c*conn z b-conn z b*ga c)=conn z b*ga c:=by noncomm_ring
 simp_rw [F,←Matrix.mulVec_mulVec,←Matrix.mulVec_sum]
 rfl
theorem spin_dirac_connection(z:ℝ):
 (∑b:I,ga b*conn z b)=(-2/(z:ℂ)) • rGamma:=by
 have E(b:I):ga b*conn z b=if b=rid then 0 else (-1/(2*(z:ℂ))) • rGamma:=by
   by_cases h:b=rid
   · subst b;rw [conn_radial,mul_zero,if_pos rfl]
   · rw [conn_boundary z b h,mul_smul_comm,←mul_assoc,up_down,one_mul,if_neg h]
 simp_rw [E]
 norm_num [rid,Fin.sum_univ_five]
 module
lemma vector_conn_dirac(z:ℝ)(c:I)(v:VectorSpin)(hR:v rid=0)(hT:gammaTrace v=0):
 (∑b:I,ga b *ᵥvectorConn z b c v)=0:=by
 simp_rw [vectorConn_formula,hR,smul_zero,zero_sub,Matrix.mulVec_neg,Matrix.mulVec_smul,
   Finset.sum_neg_distrib,←smul_sum]
 rw [show (∑b:I,ga b *ᵥv b)=gammaTrace v from rfl,hT,smul_zero,neg_zero]
/-- Actual spin part of the covariantly transverse jet. -/
lemma spin_div_connection(z:ℝ)(v:VectorSpin)(hR:v rid=0)(hT:gammaTrace v=0):
 (∑b:I,(η b:ℂ) • (conn z b *ᵥv b))=0:=by
 have E(b:I):(η b:ℂ) • (conn z b *ᵥv b)=
   (1/(2*(z:ℂ))) • (rGamma *ᵥ(ga b *ᵥv b)):=by
   by_cases h:b=rid
   · subst b;simp [conn_radial,hR]
   · rw [conn_boundary z b h,down_C,smul_mul_assoc,smul_smul,ga_r_anti b h,
       Matrix.smul_mulVec,Matrix.neg_mulVec,smul_neg,smul_neg,smul_smul,←neg_smul,←Matrix.mulVec_mulVec]
     have H:(η b:ℂ)*(η b:ℂ)=1:=by unfold η;split_ifs<;>norm_num
     have K: -((η b:ℂ)*(-1/(2*(z:ℂ))*(η b:ℂ)))=1/(2*(z:ℂ)):=by
       calc _=(η b:ℂ)*(η b:ℂ)*(1/(2*(z:ℂ))):=by ring
            _=_:=by rw [H,one_mul]
     rw [K]
 simp_rw [E,←smul_sum,←Matrix.mulVec_sum]
 rw [show (∑b:I,ga b *ᵥv b)=gammaTrace v from rfl,hT,Matrix.mulVec_zero,smul_zero]
end AdS5CFT4.Protected.Gravitino
#print axioms AdS5CFT4.Protected.Gravitino.vectorConn_formula
#print axioms AdS5CFT4.Protected.Gravitino.trace_connection
#print axioms AdS5CFT4.Protected.Gravitino.spin_dirac_connection
#print axioms AdS5CFT4.Protected.Gravitino.spin_div_connection
