import AdS5CFT4.SUSY.ScalarReality
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log
noncomputable section
namespace AdS5CFT4.Moduli.FermionAffine
open SUSY.Scalar Matrix Complex Real Set
open scoped Matrix ComplexConjugate BigOperators
abbrev Ix:=Fin 4⊕Fin 4
abbrev M8:=Matrix Ix Ix ℂ
/-- Actual chiral SU4 Yukawa tensor along affine prescribed trajectory,
with canonical root mass normalization, zero spatial momentum. -/
def U(v b t:ℝ):FourByFour:=pack ![((v*t:ℝ):ℂ)+I*(b:ℂ),0,0]
def H(v b t:ℝ):M8:=fromBlocks 0 (U v b t) (U v b t)ᴴ 0
def embed(f g:ℂ):Ix→ℂ:=Sum.elim (fun i=>if i=0 then f+I*g else 0) (fun i=>if i=1 then f-I*g else 0)
theorem actual_chiral_H_action(v b t:ℝ)(f g:ℂ):
 (H v b t).mulVec (embed f g)=embed (((v*t:ℝ):ℂ)*f+(b:ℂ)*g) ((b:ℂ)*f-((v*t:ℝ):ℂ)*g):=by
 ext k
 cases k with
 | inl i=>fin_cases i <;>
   simp [H,U,pack,embed,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_four] <;>ring_nf <;>simp [Complex.I_sq] <;>ring
 | inr i=>fin_cases i <;>
   simp [H,U,pack,embed,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_four,Complex.star_def] <;>ring_nf <;>simp [Complex.I_sq] <;>ring
lemma actual_embed_norm(f g:ℂ):(∑i:Ix,Complex.normSq (embed f g i))=2*(Complex.normSq f+Complex.normSq g):=by
 simp [embed,Fintype.sum_sum_type,Fin.sum_univ_four,Complex.normSq_apply,Complex.add_re,Complex.add_im,
   Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im] <;>ring
lemma embed_inj {f g F G:ℂ}(h:embed f g=embed F G):f=F ∧ g=G:=by
 have A:=congrFun h (Sum.inl (0:Fin 4))
 have B:=congrFun h (Sum.inr (1:Fin 4))
 simp only [embed,Sum.elim_inl,Sum.elim_inr,if_pos rfl,if_true] at A B
 have C:f=F:=by linear_combination (A+B)/2
 have D:Complex.I*(g-G)=0:=by linear_combination (A-B)/2
 exact ⟨C,sub_eq_zero.mp ((mul_eq_zero.mp D).resolve_left Complex.I_ne_zero)⟩
lemma embed_smul(c f g:ℂ):c • embed f g=embed (c*f) (c*g):=by
 funext k
 cases k with
 | inl i=>by_cases h:i=0 <;>simp [embed,h,Pi.smul_apply,smul_eq_mul] <;>ring
 | inr i=>by_cases h:i=1 <;>simp [embed,h,Pi.smul_apply,smul_eq_mul] <;>ring
lemma embed_jet {f g:ℝ→ℂ}{df dg:ℂ}{t:ℝ}(hf:HasDerivAt f df t)(hg:HasDerivAt g dg t)(k:Ix):
 HasDerivAt (fun s=>embed (f s) (g s) k) (embed df dg k) t:=by
 cases k with
 | inl i=>
   by_cases h:i=0
   · simpa [embed,h] using hf.fun_add (hg.const_mul I)
   · simpa [embed,h] using hasDerivAt_const t (0:ℂ)
 | inr i=>
   by_cases h:i=1
   · simpa [embed,h] using hf.fun_sub (hg.const_mul I)
   · simpa [embed,h] using hasDerivAt_const t (0:ℂ)
structure SpinMode(v b:ℝ) where
 f:ℝ→ℂ
 g:ℝ→ℂ
 df:ℝ→ℂ
 dg:ℝ→ℂ
 first:∀t,HasDerivAt f (df t) t
 second:∀t,HasDerivAt g (dg t) t
 rowf:∀t,df t= -I*(((v*t:ℝ):ℂ)*f t+(b:ℂ)*g t)
 rowg:∀t,dg t= -I*((b:ℂ)*f t-((v*t:ℝ):ℂ)*g t)
theorem actual_chiral_schrodinger {v b:ℝ}(M:SpinMode v b)(t:ℝ):
 I • embed (M.df t) (M.dg t)=(H v b t).mulVec (embed (M.f t) (M.g t)):=by
 rw [embed_smul,actual_chiral_H_action,M.rowf,M.rowg]
 have E:Complex.I*(-Complex.I)=1:=by rw [mul_neg,←pow_two,Complex.I_sq,neg_neg]
 simp only [←mul_assoc,E,one_mul]
def normRead {v b:ℝ}(M:SpinMode v b)(t:ℝ):ℝ:=Complex.normSq (M.f t)+Complex.normSq (M.g t)
lemma norm_read_is_actual {v b:ℝ}(M:SpinMode v b)(t:ℝ):
 (∑i:Ix,Complex.normSq (embed (M.f t) (M.g t) i))/2=normRead M t:=by
 rw [actual_embed_norm];unfold normRead;ring
theorem true_norm_jet {v b:ℝ}(M:SpinMode v b)(t:ℝ):HasDerivAt (normRead M) 0 t:=by
 have Cf:HasDerivAt (fun s=>conj (M.f s)) (conj (M.df t)) t:=
   conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (M.first t)
 have Cg:HasDerivAt (fun s=>conj (M.g s)) (conj (M.dg t)) t:=
   conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (M.second t)
 have D:=reCLM.hasFDerivAt.comp_hasDerivAt t ((Cf.fun_mul (M.first t)).fun_add (Cg.fun_mul (M.second t)))
 have E:(fun s=>((conj (M.f s)*M.f s)+(conj (M.g s)*M.g s)).re)=normRead M:=by
   funext s;simp [normRead,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;>ring
 change HasDerivAt (fun s=>((conj (M.f s)*M.f s)+(conj (M.g s)*M.g s)).re) _ t at D
 rw [E] at D
 apply D.congr_deriv
 rw [M.rowf,M.rowg]
 simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] <;>ring
theorem actual_norm_const {v b:ℝ}(M:SpinMode v b)(t:ℝ):normRead M t=normRead M 0:=by
 have E:EqOn (normRead M) (fun _=>normRead M 0) univ:=
   isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
    (fun s _=>(true_norm_jet M s).differentiableAt.differentiableWithinAt)
    (differentiableOn_const _) (fun s _=>by rw [(true_norm_jet M s).deriv,deriv_const])
    (mem_univ (0:ℝ)) rfl
 exact E (mem_univ t)
/-- Squared first-order Hamiltonian contains the spin shift +iv. -/
def shiftedFreq(v b t:ℝ):ℂ:=((b^2+v^2*t^2:ℝ):ℂ)+I*(v:ℂ)
structure UpperMode(v b:ℝ) where
 f:ℝ→ℂ
 df:ℝ→ℂ
 ddf:ℝ→ℂ
 first:∀t,HasDerivAt f (df t) t
 second:∀t,HasDerivAt df (ddf t) t
 ode:∀t,ddf t= -shiftedFreq v b t*f t
def lower {v b:ℝ}(F:UpperMode v b)(t:ℝ):ℂ:=(I*F.df t-((v*t:ℝ):ℂ)*F.f t)/(b:ℂ)
def lowerD {v b:ℝ}(F:UpperMode v b)(t:ℝ):ℂ:=(I*F.ddf t-(v:ℂ)*F.f t-((v*t:ℝ):ℂ)*F.df t)/(b:ℂ)
lemma lower_jet {v b:ℝ}(F:UpperMode v b)(t:ℝ):HasDerivAt (lower F) (lowerD F t) t:=by
 have J:HasDerivAt (fun x:ℝ=>((v*x:ℝ):ℂ)) (v:ℂ) t:=by
   simpa [Complex.ofReal_mul] using (Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul (v:ℂ)
 have D:=(((F.second t).const_mul I).sub (J.mul (F.first t))).div_const (b:ℂ)
 apply D.congr_deriv
 unfold lowerD
 change (I*F.ddf t-((v:ℂ)*F.f t+((v*t:ℝ):ℂ)*F.df t))/(b:ℂ)=_
 ring
def fromUpper {v b:ℝ}(bp:b≠0)(F:UpperMode v b):SpinMode v b where
 f:=F.f
 g:=lower F
 df:=F.df
 dg:=lowerD F
 first:=F.first
 second:=lower_jet F
 rowf:=fun t=>by
   unfold lower
   have B:(b:ℂ)≠0:=by exact_mod_cast bp
   field_simp [B]
   ring_nf
   rw [Complex.I_sq]
   ring
 rowg:=fun t=>by
   unfold lowerD lower
   rw [F.ode]
   unfold shiftedFreq
   push_cast
   have B:(b:ℂ)≠0:=by exact_mod_cast bp
   field_simp [B]
   ring_nf;simp [Complex.I_sq] <;>ring
#print axioms actual_chiral_H_action
#print axioms norm_read_is_actual
#print axioms actual_chiral_schrodinger
#print axioms true_norm_jet
#print axioms actual_norm_const
#print axioms fromUpper
end AdS5CFT4.Moduli.FermionAffine
