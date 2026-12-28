import AdS5CFT4.SUSY.ShortRecombineActions

/-! Physical compact energy, SU(4) Dynkin weights and the
spectator Lorentz spin of a semishort candidate. Their shifts
are checked on actual supermatrix units, not assigned labels.
The additional bracket law is required only on these genuine
Cartan generators and the earlier selected Q/L corner. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.Gap
open BPS SharedGrading Matrix
inductive Extra | E | R0 | R1 | R2 | Other
def extCartan(side:Bool):Extra→SMat
 | .E=>energy
 | .R0=>BPS.h0
 | .R1=>BPS.h1
 | .R2=>BPS.h2
 | .Other=>spin (!side)
def shift(side:Bool):Extra→ℂ
 | .E=>1/2
 | .R0=>if side then 1 else 0
 | .R1=>0
 | .R2=>if side then 0 else 1
 | .Other=>0

theorem ext_q_bracket(side:Bool)(c:Extra)(i:Fin 2):
 superBracket false true (extCartan side c) (q side i)=shift side c • q side i:=by
 cases c <;>cases side <;>fin_cases i <;>
  norm_num [extCartan,shift,energy,Fin.sum_univ_two,BPS.h0,BPS.h1,BPS.h2,spin,h,root,q,ac_formula,partner,raising,superBracket,west,east,ts,fs,sg,tP,tM,fP,fM,diagEntry,add_mul,mul_add,sub_mul,mul_sub,Matrix.mul_smul,Matrix.smul_mul,smul_smul] <;>module

theorem ext_l_bracket(side:Bool)(c:Extra):
 superBracket false false (extCartan side c) (jm side)=0:=by
 cases c <;>cases side <;>
  norm_num [extCartan,energy,Fin.sum_univ_two,BPS.h0,BPS.h1,BPS.h2,spin,h,root,jm,ac_formula,superBracket,west,east,ts,fs,sg,tP,tM,fP,fM,diagEntry,add_mul,mul_add,sub_mul,mul_sub,Matrix.mul_smul,Matrix.smul_mul,smul_smul] <;>module

variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
variable {side:Bool}(R:Rep side V)
structure ExtLaw:Prop where
 qlaw:∀c i,R.op (superBracket false true (extCartan side c) (q side i))=
     superBracket false true (R.op (extCartan side c)) (R.op (q side i))
 llaw:∀c,R.op (superBracket false false (extCartan side c) (jm side))=
     superBracket false false (R.op (extCartan side c)) (R.op (jm side))
def CX(c:Extra):Module.End ℂ V:=R.op (extCartan side c)

variable (p:ExtLaw R)
include p
lemma extQ(c:Extra)(i:Fin 2)(v:V):
 CX R c (Q R i v)-Q R i (CX R c v)=shift side c • Q R i v:=by
 have E:=congrArg (fun A:Module.End ℂ V=>A v) (p.qlaw c i)
 rw [ext_q_bracket,map_smul,LinearMap.smul_apply] at E
 simpa [CX,Q,superBracket,Module.End.mul_apply] using E.symm
lemma extL(c:Extra)(v:V):CX R c (L R v)=L R (CX R c v):=by
 have E:=congrArg (fun A:Module.End ℂ V=>A v) (p.llaw c)
 rw [ext_l_bracket,map_zero,LinearMap.zero_apply] at E
 apply sub_eq_zero.mp
 simpa [CX,L,superBracket,Module.End.mul_apply] using E.symm

lemma extQ_eigen(c:Extra)(i:Fin 2)(v:V)(lam:ℂ)(h:CX R c v=lam • v):
 CX R c (Q R i v)=(lam+shift side c) • Q R i v:=by
 have E:=extQ R p c i v
 rw [h,map_smul] at E
 rw [sub_eq_iff_eq_add.mp E,add_smul]
 abel
lemma extL_eigen(c:Extra)(v:V)(lam:ℂ)(h:CX R c v=lam • v):
 CX R c (L R v)=lam • L R v:=by rw [extL R p,h,map_smul]

/-- A spinful first descendant shifts the physical Cartans
by the charge of the actual Q matrix; the scalar second
descendant carries twice this shift. -/
theorem low_extra(c:Extra)(v:V)(j:ℝ)(lam:ℂ)(h:CX R c v=lam • v):
 CX R c (lowDesc R v j)=(lam+shift side c) • lowDesc R v j:=by
 unfold lowDesc
 rw [map_sub,map_smul,extQ_eigen R p c 1 v lam h,
  extQ_eigen R p c 0 (L R v) lam (extL_eigen R p c v lam h)]
 module
theorem second_extra(c:Extra)(v:V)(lam:ℂ)(h:CX R c v=lam • v):
 CX R c (secondDesc R v)=(lam+2*shift side c) • secondDesc R v:=by
 unfold secondDesc
 rw [extQ_eigen R p c 0 (Q R 1 v) (lam+shift side c) (extQ_eigen R p c 1 v lam h)]
 congr 1
 ring

omit p
def values(Δ a b c spectator:ℝ):Extra→ℂ
 | .E=>Δ
 | .R0=>a
 | .R1=>b
 | .R2=>c
 | .Other=>spectator
def physicalLabels(v:V)(Δ a b c spectator:ℝ):Prop:=
 ∀r:Extra,CX R r v=values Δ a b c spectator r • v
include p
theorem physical_low_labels(v:V)(j Δ a b c spectator:ℝ)
 (h:physicalLabels R v Δ a b c spectator):
 physicalLabels R (lowDesc R v j) (Δ+1/2)
  (a+(if side then 1 else 0)) b (c+(if side then 0 else 1)) spectator:=by
 intro r
 have E:=low_extra R p r v j _ (h r)
 cases r <;>cases side <;>simpa [values,shift] using E

theorem physical_second_labels(v:V)(Δ a b c spectator:ℝ)
 (h:physicalLabels R v Δ a b c spectator):
 physicalLabels R (secondDesc R v) (Δ+1)
  (a+(if side then 2 else 0)) b (c+(if side then 0 else 2)) spectator:=by
 intro r
 have E:=second_extra R p r v _ (h r)
 cases r <;>cases side <;>simpa [values,shift] using E

#print axioms ext_q_bracket
#print axioms ext_l_bracket
#print axioms physical_low_labels
#print axioms physical_second_labels
end AdS5CFT4.SUSY.Super.Gap
