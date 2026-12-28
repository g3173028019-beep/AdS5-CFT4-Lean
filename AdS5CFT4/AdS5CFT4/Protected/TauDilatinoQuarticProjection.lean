import AdS5CFT4.Protected.DilatinoBreathingWitten
import AdS5CFT4.Protected.DerivativeContactKernel
noncomputable section
namespace AdS5CFT4.Protected.TauDilatinoQuartic
open AdS5CFT4.Protected.DilatinoWitten (E4 Y B Bsub sourceC density_product)
open AdS5CFT4.Protected.Dilatino AdS5CFT4.Protected.RS5
open AdS5CFT4.Protected.Witten.Contact AdS5CFT4.SUSY.SchurKK Matrix Finset Real MeasureTheory Set Filter
open AdS5CFT4.Protected.Witten.Contact.Four (separated integrable_four)
open AdS5CFT4.Protected.Witten.Contact.Four.Derivative (vertical horizontal pair_bound)
open scoped Topology
def axis(t:ℝ):E4:=EuclideanSpace.single 0 t
def Aline(P:Point 4)(t:ℝ):I→ℂ:=CX (Y P.1 (P.2-axis t))
def SL(P:Point 4)(t:ℝ):Mat:=S (Aline P t)
def Dq(P:Point 4)(t:ℝ):ℝ:=dist P.2 (axis t)^2+P.1^2
def ker(P:Point 4)(t:ℝ):ℝ:=Kraw 4 P.1 P.2 (axis t)
lemma axis_read(t:ℝ):axis t 0=t:=by simp [axis,EuclideanSpace.single,PiLp.single_apply]
lemma axis_ne{a b:ℝ}(h:a≠b):axis a≠axis b:=by intro H;exact h (by simpa [axis_read] using congrArg (fun v:E4=>v 0) H)
lemma all_separated:separated (axis (-1)) (axis 1) (axis (-2)) (axis 2):=by refine ⟨axis_ne (by norm_num),axis_ne (by norm_num),axis_ne (by norm_num),axis_ne (by norm_num),axis_ne (by norm_num),axis_ne (by norm_num)⟩
lemma Dq_pos(P:Point 4)(hz:0<P.1)(t:ℝ):0<Dq P t:=by unfold Dq;positivity
lemma Dq_read(P:Point 4)(t:ℝ):Q (Aline P t)=(Dq P t:ℂ):=by
 unfold Aline Dq;rw [q_real,DilatinoWitten.qY,dist_eq_norm,add_comm]
lemma ax1(P:Point 4)(t:ℝ):Aline P t 1=(P.2 0-t:ℝ):=by
 change ((P.2-axis t) 0:ℂ)=_
 simp [PiLp.sub_apply,axis_read]
lemma Baxis(t:ℝ):B (axis t)=(t:ℂ) • Γ 1:=by unfold B axis S;norm_num [Y,CX,EuclideanSpace.single,PiLp.single_apply,Fin.sum_univ_succ]
lemma Sshift(P:Point 4)(r s:ℝ):SL P s=SL P r+((r-s:ℝ):ℂ) • Γ 1:=by
 unfold SL Aline;rw [DilatinoWitten.slashY,DilatinoWitten.slashY,Bsub,Bsub,Baxis,Baxis]
 push_cast;module
lemma qs(P:Point 4)(r s:ℝ):Dq P s=Dq P r+2*(r-s)*(P.2 0-r)+(r-s)^2:=by
 unfold Dq axis
 simp only [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply,EuclideanSpace.single,PiLp.single_apply,Fin.sum_univ_succ]
 norm_num;ring
/-- True chiral component from independent fermion sources. -/
def read(M:Mat):ℂ:=(Γ 1*Pr 1*M*Pr (-1)).trace/2
lemma read_add(A B:Mat):read (A+B)=read A+read B:=by unfold read;simp [mul_add,add_mul,trace_add];ring
lemma read_smul(c:ℂ)(A:Mat):read (c • A)=c*read A:=by unfold read;simp [mul_smul_comm,smul_mul_assoc,trace_smul,smul_eq_mul];ring
lemma read_sub(A B:Mat):read (A-B)=read A-read B:=by unfold read;simp [mul_sub,sub_mul,trace_sub];ring
lemma read_gamma(i:I):read (Γ i)=if i=1 then 1 else 0:=by
 unfold read;rw [projector_blocks.1,projector_blocks.2]
 fin_cases i <;>norm_num [Γ,radial,off,fourth,fromBlocks_multiply,trace_fromBlocks,sig,AdS5CFT4.SUSY.pauli,Matrix.mul_apply,Matrix.trace,Matrix.diag,Fin.sum_univ_two,Matrix.one_apply,Complex.I_mul_I]
lemma read_slash(X:I→ℂ):read (S X)=X 1:=by
 unfold read S
 simp_rw [mul_sum,sum_mul,trace_sum]
 rw [Finset.sum_div]
 change (∑i:I,read (X i • Γ i))=_
 simp_rw [read_smul,read_gamma,mul_ite,mul_one,mul_zero]
 simp
/-- Original noncommuting Clifford product. -/
theorem triple(X:I→ℂ)(u v:ℂ):
 S X*(S X+u • Γ 1)*(S X+v • Γ 1)=
 (Q X+2*u*X 1+u*v) • S X+(Q X*(v-u)) • Γ 1:=by
 have H:Γ 1*S X=(2*X 1) • (1:Mat)-S X*Γ 1:=by rw [←slash_anti X 1];module
 have G:S X*Γ 1*S X=(2*X 1) • S X-Q X • Γ 1:=by
   rw [mul_assoc,H,mul_sub,mul_smul_comm,mul_one,←mul_assoc,slash_square,smul_mul_assoc,one_mul]
 calc _=S X*S X*S X+v • (S X*S X*Γ 1)+u • (S X*Γ 1*S X)+(u*v) • (S X*Γ 1*Γ 1):=by
       simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,smul_smul];module
      _=_:=by rw [G,slash_square,smul_mul_assoc,one_mul,smul_mul_assoc,one_mul,mul_assoc (S X) (Γ 1) (Γ 1),gamma_square,mul_one];module
lemma read_SL(P:Point 4)(r:ℝ):read (SL P r)=(P.2 0-r:ℝ):=by unfold SL;rw [read_slash,ax1]
lemma triple_c(P:Point 4):read (SL P (-1)*SL P (-2)*SL P 1)=((Dq P (-2)-3)*(P.2 0+1)-3*Dq P (-1):ℝ):=by
 rw [Sshift P (-1) (-2),Sshift P (-1) 1]
 unfold SL;push_cast;rw [triple,read_add,read_smul,read_smul,read_slash,read_gamma,Dq_read,ax1]
 norm_num
 have E:Dq P (-2)=Dq P (-1)+2*(P.2 0+1)+1:=by linarith [qs P (-1) (-2)]
 rw [E];push_cast;ring
lemma triple_d(P:Point 4):read (SL P (-1)*SL P 2*SL P 1)=((Dq P 2-3)*(P.2 0+1)+Dq P (-1):ℝ):=by
 rw [Sshift P (-1) 2,Sshift P (-1) 1]
 unfold SL;push_cast;rw [triple,read_add,read_smul,read_smul,read_slash,read_gamma,Dq_read,ax1]
 norm_num
 have E:Dq P 2=Dq P (-1)-6*(P.2 0+1)+9:=by linarith [qs P (-1) 2]
 rw [E];push_cast;ring <;>simp
/-- Orthogonal scalar source jets from actual Poincare derivatives. -/
def kj(P:Point 4)(p:ℝ):I→ℝ:=Fin.cases (P.1*deriv (fun z=>Kraw 4 z P.2 (axis p)) P.1) (fun i=>P.1*deriv (fun t=>Kraw 4 P.1 (P.2+AdS5CFT4.Protected.Witten.step i t) (axis p)) 0)
lemma true_kj(P:Point 4)(hz:0<P.1)(p:ℝ)(i:I):
 (kj P p i:ℂ)=(ker P p:ℂ)*(4*de i 0-8*(P.1:ℂ)*Aline P p i/(Dq P p:ℂ)):=by
 refine Fin.cases ?_ (fun j=>?_ ) i
 · unfold kj ker de Aline Dq;rw [Fin.cases_zero,vertical hz];simp [CX,Y]
   push_cast;field_simp [show (P.1:ℂ)≠0 by exact_mod_cast hz.ne',show ((dist P.2 (axis p)^2+P.1^2:ℝ):ℂ)≠0 by exact_mod_cast (Dq_pos P hz p).ne'];ring
 · unfold kj ker de Aline Dq;rw [Fin.cases_succ,horizontal hz];simp [CX,Y,PiLp.sub_apply]
   push_cast;ring
def skew(P:Point 4):Mat:=S (fun i=>((ker P (-2)*kj P 2 i-ker P 2*kj P (-2) i:ℝ):ℂ))
lemma skew_read(P:Point 4)(hz:0<P.1):skew P=(8*(P.1:ℂ)*(ker P (-2):ℂ)*(ker P 2:ℂ)) • ((1/(Dq P (-2):ℂ)) • SL P (-2)-(1/(Dq P 2:ℂ)) • SL P 2):=by
 unfold skew
 have H(i:I):((ker P (-2)*kj P 2 i-ker P 2*kj P (-2) i:ℝ):ℂ)=(8*(P.1:ℂ)*(ker P (-2):ℂ)*(ker P 2:ℂ))*(Aline P (-2) i/(Dq P (-2):ℂ)-Aline P 2 i/(Dq P 2:ℂ)):=by push_cast;rw [true_kj P hz,true_kj P hz];ring
 simp_rw [H];unfold SL S
 simp only [mul_sub,sub_smul,smul_smul,sum_sub_distrib,smul_sub,←smul_sum]
 apply congrArg₂ (· - ·)
 all_goals
   rw [Finset.smul_sum]
   simp only [smul_smul]
   apply sum_congr rfl
   intro i _
   apply congrArg (fun c : ℂ => c • Γ i)
   ring
def base(P:Point 4):ℝ:=AdS5CFT4.Protected.Witten.Contact.Four.density 4 (axis (-1)) (axis 1) (axis (-2)) (axis 2) P
def numerator(P:Point 4):ℝ:= -3*(P.2 0+1)*(1/Dq P (-2)-1/Dq P 2)-3*Dq P (-1)/Dq P (-2)-Dq P (-1)/Dq P 2
def tensorDensity(P:Point 4):ℝ:=base P*numerator P
/-- Literal derivative composite connection times fermion pair,
independently normalized source constants. -/
def original(P:Point 4):ℂ:=(-(sourceC 4)^4*P.1^(-(5:ℝ))*AdS5CFT4.Protected.Dilatino.density 4 (Y P.1 (P.2-axis (-1)))*AdS5CFT4.Protected.Dilatino.density 4 (Y P.1 (P.2-axis 1)):ℝ)*read (SL P (-1)*skew P*SL P 1)
theorem true_contact_density(P:Point 4)(hz:0<P.1):original P=(-(8*(sourceC 4)^4):ℝ)*(tensorDensity P:ℝ):=by
 unfold original
 rw [skew_read P hz]
 simp only [mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,read_smul,read_sub,triple_c,triple_d]
 have E:=congrArg (fun r:ℝ=>(r:ℂ)) (density_product 4 P.1 hz P.2 (axis (-1)) (axis 1));push_cast at E
 have A:(Dq P (-2):ℂ)≠0:=by exact_mod_cast (Dq_pos P hz (-2)).ne'
 have BB:(Dq P 2:ℂ)≠0:=by exact_mod_cast (Dq_pos P hz 2).ne'
 have J:(1/(Dq P (-2):ℂ))*(((Dq P (-2)-3)*(P.2 0+1)-3*Dq P (-1):ℝ):ℂ)-(1/(Dq P 2:ℂ))*(((Dq P 2-3)*(P.2 0+1)+Dq P (-1):ℝ):ℂ)=(numerator P:ℂ):=by unfold numerator;push_cast;field_simp [A,BB] <;>ring
 push_cast
 calc _= -(8*(sourceC 4:ℂ)^4)*((P.1^(-(5:ℝ)):ℝ):ℂ)*(ker P (-2):ℂ)*(ker P 2:ℂ)*((P.1:ℂ)*(AdS5CFT4.Protected.Dilatino.density 4 (Y P.1 (P.2-axis (-1))):ℂ)*(AdS5CFT4.Protected.Dilatino.density 4 (Y P.1 (P.2-axis 1)):ℂ))*((1/(Dq P (-2):ℂ))*(((Dq P (-2)-3)*(P.2 0+1)-3*Dq P (-1):ℝ):ℂ)-(1/(Dq P 2:ℂ))*(((Dq P 2-3)*(P.2 0+1)+Dq P (-1):ℝ):ℂ)):=by push_cast;ring
      _=_:=by rw [E,J];unfold tensorDensity base AdS5CFT4.Protected.Witten.Contact.Four.density ker;push_cast;ring
#print axioms triple
#print axioms read_gamma
#print axioms skew_read
#print axioms true_contact_density
end AdS5CFT4.Protected.TauDilatinoQuartic
