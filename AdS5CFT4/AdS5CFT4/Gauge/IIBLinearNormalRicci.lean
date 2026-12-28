import AdS5CFT4.Gauge.IIBLinearConnection
/-! Actual first variation of the original local Ricci jet at a normal
coordinate point. The background first metric derivatives vanish
but its second derivatives and curvature are arbitrary. The
inverse variation against the background second derivatives is
retained; the connection-quadratic terms vanish to first order,
proved by actual derivatives rather than assumed by order counting. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBLinear
open Matrix Real Filter
open scoped Topology BigOperators
variable {ι:Type*}[Fintype ι][DecidableEq ι]

theorem matrix_product_jet {A B:ℝ→Mat ι}{C D:Mat ι}{x:ℝ}
    (h:EntryJet A C x)(k:EntryJet B D x):
    EntryJet (fun t=>A t*B t) (C*B x+A x*D) x:=by
  intro i j
  simp only [Matrix.mul_apply,Matrix.add_apply,←Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun l _=>(matrix_entry_jet h i l).fun_mul (matrix_entry_jet k l j))

def Gpath(G H:Mat ι)(t:ℝ):Mat ι:=G+t•H
def Dpath(D:DMat ι)(t:ℝ):DMat ι:=fun a=>t•D a
def Epath(E F:DDMat ι)(t:ℝ):DDMat ι:=fun a b=>E a b+t•F a b

@[simp] theorem Gpath0(G H:Mat ι):Gpath G H 0=G:=by simp [Gpath]
@[simp] theorem Dpath0(D:DMat ι):Dpath D 0=0:=by funext a;simp [Dpath]
@[simp] theorem Epath0(E F:DDMat ι):Epath E F 0=E:=by funext a b;simp [Epath]

theorem Dpath_jet(D:DMat ι)(a:ι):EntryJet (fun t=>Dpath D t a) (D a) 0:=by
  intro i j
  simpa only [Dpath,Matrix.smul_apply,smul_eq_mul,one_mul] using (hasDerivAt_id' (0:ℝ)).mul_const (D a i j)
theorem Epath_jet(E F:DDMat ι)(a b:ι):EntryJet (fun t=>Epath E F t a b) (F a b) 0:=by
  intro i j
  simpa only [Epath,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const (F a b i j)).const_add (E a b i j)
theorem Gpath_jet(G H:Mat ι):EntryJet (Gpath G H) H 0:=by
  intro i j
  simpa only [Gpath,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const (H i j)).const_add (G i j)

@[simp] theorem low_zero(a i j:ι):low (0:DMat ι) a i j=0:=by simp [low]
@[simp] theorem gamma_zero(G:Mat ι)(k i j:ι):gamma G (0:DMat ι) k i j=0:=by simp [gamma]

theorem normal_gamma_jet(G H:Mat ι)(D:DMat ι)(gn:G.det≠0)(k i j:ι):
    HasDerivAt (fun t=>gamma (Gpath G H t) (Dpath D t) k i j) (gamma G D k i j) 0:=by
  have J:=actual_christoffel_variation (Gpath_jet G H) (by simpa using gn) (Dpath_jet D) k i j
  simpa only [Gpath0,Dpath0,gammaVariation,low_zero,mul_zero,zero_add,gamma] using J

theorem normal_invPart_jet(G H:Mat ι)(D:DMat ι)(gn:G.det≠0)(a:ι):
    EntryJet (fun t=>invVariation (Gpath G H t) (Dpath D t a)) (invVariation G (D a)) 0:=by
  have I:EntryJet (fun t=>(Gpath G H t)⁻¹) (invVariation G H) 0:=actual_metric_jet G H gn
  have NI:EntryJet (fun t=>-(Gpath G H t)⁻¹) (-(invVariation G H)) 0:=fun i j=>(I i j).neg
  have P:=matrix_product_jet NI (Dpath_jet D a)
  have Q:=matrix_product_jet P I
  simpa only [invVariation,Gpath0,Dpath0,Pi.zero_apply,mul_zero,zero_add,zero_mul,add_zero] using Q

def linearGammaPart(G H:Mat ι)(E F:DDMat ι)(a k i j:ι):ℝ:=
  ∑l:ι,(invVariation G H k l*low (E a) l i j+G⁻¹ k l*low (F a) l i j)

theorem normal_gammaPart_jet(G H:Mat ι)(D:DMat ι)(E F:DDMat ι)(gn:G.det≠0)(a k i j:ι):
    HasDerivAt (fun t=>gammaPart (Gpath G H t) (Dpath D t) (Epath E F t) a k i j)
      (linearGammaPart G H E F a k i j) 0:=by
  have I:EntryJet (fun t=>(Gpath G H t)⁻¹) (invVariation G H) 0:=actual_metric_jet G H gn
  have V:=normal_invPart_jet G H D gn a
  have Q(l:ι):HasDerivAt (fun t=>invVariation (Gpath G H t) (Dpath D t a) k l*low (Dpath D t) l i j) 0 0:=by
    have T:=(matrix_entry_jet V k l).fun_mul (low_jet (Dpath_jet D) l i j)
    simpa only [Gpath0,Dpath0,Pi.zero_apply,invVariation,mul_zero,zero_mul,low_zero,Matrix.zero_apply,zero_add] using T
  have P(l:ι):HasDerivAt (fun t=>(Gpath G H t)⁻¹ k l*low (Epath E F t a) l i j)
      (invVariation G H k l*low (E a) l i j+G⁻¹ k l*low (F a) l i j) 0:=by
    have T:=(matrix_entry_jet I k l).fun_mul (low_jet (Epath_jet E F a) l i j)
    simpa only [Gpath0,Epath0] using T
  have K:=HasDerivAt.fun_sum (u:=Finset.univ) (fun l _=>(Q l).fun_add (P l))
  simpa only [gammaPart,gammaVariation,linearGammaPart,zero_add] using K

def linearRicci(G H:Mat ι)(E F:DDMat ι)(i j:ι):ℝ:=
  ∑k:ι,(linearGammaPart G H E F k k i j-linearGammaPart G H E F j k i k)

theorem normal_actual_Ricci_variation(G H:Mat ι)(D:DMat ι)(E F:DDMat ι)(gn:G.det≠0)(i j:ι):
    HasDerivAt (fun t=>ricciJet (Gpath G H t) (Dpath D t) (Epath E F t) i j)
      (linearRicci G H E F i j) 0:=by
  have L:HasDerivAt (fun t=>∑k:ι,(gammaPart (Gpath G H t) (Dpath D t) (Epath E F t) k k i j-
      gammaPart (Gpath G H t) (Dpath D t) (Epath E F t) j k i k)) (linearRicci G H E F i j) 0:=
    HasDerivAt.fun_sum (u:=Finset.univ) (fun k _=>(normal_gammaPart_jet G H D E F gn k k i j).fun_sub
      (normal_gammaPart_jet G H D E F gn j k i k))
  have K(k l:ι):HasDerivAt
    (fun t=>gamma (Gpath G H t) (Dpath D t) k k l*gamma (Gpath G H t) (Dpath D t) l i j-
      gamma (Gpath G H t) (Dpath D t) k j l*gamma (Gpath G H t) (Dpath D t) l i k) 0 0:=by
    have Q:=((normal_gamma_jet G H D gn k k l).fun_mul (normal_gamma_jet G H D gn l i j)).fun_sub
      ((normal_gamma_jet G H D gn k j l).fun_mul (normal_gamma_jet G H D gn l i k))
    simpa only [Gpath0,Dpath0,gamma_zero,mul_zero,zero_mul,zero_add,sub_zero] using Q
  have Q:=HasDerivAt.fun_sum (u:=Finset.univ) (fun k _=>HasDerivAt.fun_sum (u:=Finset.univ) (fun l _=>K k l))
  simpa only [ricciJet,Finset.sum_const_zero,add_zero] using L.fun_add Q

#print axioms normal_invPart_jet
#print axioms normal_gammaPart_jet
#print axioms normal_actual_Ricci_variation
end AdS5CFT4.Gauge.IIBLinear
