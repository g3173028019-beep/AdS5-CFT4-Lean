import AdS5CFT4.Localization.RectangleMidpointWeights
import Mathlib.Analysis.Complex.RealDeriv
/-! True width-derivative of the upper simple residue on the open
positive-width line. This accounts for the motion of the poles, not
only a pointwise derivative holding the pole fixed. -/
noncomputable section
open Real Complex Finset
namespace AdS5CFT4.Localization.RectangleMidpoint
def Cedge(A:ℂ)(B d:ℝ):ℂ:=1-(B:ℂ)/((d:ℂ)*((d:ℂ)+2*I*A))
def CedgeD(A:ℂ)(B d:ℝ):ℂ:=2*I*(B:ℂ)/((d:ℂ)*((d:ℂ)+2*I*A)^2)
def Cupper{N:ℕ}(A:ℂ)(B:ℝ)(a:Fin N→ℝ)(i:Fin N):ℂ:=
  -(B:ℂ)/(2*A)*(∏j∈univ.erase i,Cedge A B (a i-a j))
def upperJet{N:ℕ}(A B:ℝ)(a:Fin N→ℝ)(i:Fin N):ℂ:=
  (B:ℂ)/(2*(A:ℂ)^2)*upperProduct A B a i-
  I*(B:ℂ)^2/(A:ℂ)*(∑j∈univ.erase i,1/(((a i-a j:ℝ):ℂ)*(((a i-a j:ℝ):ℂ)+2*I*(A:ℂ))^2)*
    (∏k∈(univ.erase i).erase j,termEdge A B (a i-a k)))
theorem Cedge_deriv {A:ℝ}(A0:0<A)(B d:ℝ)(D:d≠0):
    HasDerivAt (fun z:ℂ↦Cedge z B d) (CedgeD A B d) (A:ℂ):=by
  have E:((d:ℂ)+2*I*(A:ℂ))≠0:=by intro H;have J:=congrArg Complex.im H;simp [mul_im] at J;linarith
  have H:(d:ℂ)≠0:=by exact_mod_cast D
  have G:=((((hasDerivAt_id (A:ℂ)).const_mul (2*I)).const_add (d:ℂ)).const_mul (d:ℂ))
  unfold Cedge CedgeD
  convert ((hasDerivAt_const (A:ℂ) (B:ℂ)).fun_div G (mul_ne_zero H E)).const_sub 1 using 1
  simp [id_eq]
  field_simp [H,E] <;>simp only [id_eq] <;>ring
theorem upper_deriv {N:ℕ}{A:ℝ}(A0:0<A)(B:ℝ)(a:Fin N→ℝ)(H:Function.Injective a)(i:Fin N):
    HasDerivAt (fun z:ℂ↦Cupper z B a i) (upperJet A B a i) (A:ℂ):=by
  have A1:(A:ℂ)≠0:=by exact_mod_cast A0.ne'
  have D:=HasDerivAt.fun_finsetProd (u:=univ.erase i) (fun j J↦Cedge_deriv A0 B (a i-a j) (sub_ne_zero.mpr (H.ne (Ne.symm (mem_erase.mp J).1))))
  have F:= (hasDerivAt_const (A:ℂ) (-(B:ℂ))).fun_div ((hasDerivAt_id (A:ℂ)).const_mul 2)
    (mul_ne_zero (by norm_num) A1)
  unfold Cupper
  convert F.fun_mul D using 1
  · rfl
  unfold upperJet upperProduct CedgeD termEdge Cedge
  simp only [id_eq,zero_mul,zero_sub,one_mul,smul_eq_mul]
  have K:(∑j∈univ.erase i,
      (∏k∈(univ.erase i).erase j,(1-(B:ℂ)/(((a i-a k:ℝ):ℂ)*(((a i-a k:ℝ):ℂ)+2*I*(A:ℂ)))))*
      (2*I*(B:ℂ)/(((a i-a j:ℝ):ℂ)*(((a i-a j:ℝ):ℂ)+2*I*(A:ℂ))^2)))=
      (2*I*(B:ℂ))*(∑j∈univ.erase i,1/(((a i-a j:ℝ):ℂ)*(((a i-a j:ℝ):ℂ)+2*I*(A:ℂ))^2)*
      (∏k∈(univ.erase i).erase j,(1-(B:ℂ)/(((a i-a k:ℝ):ℂ)*(((a i-a k:ℝ):ℂ)+2*I*(A:ℂ)))))):=by
    rw [mul_sum]
    apply sum_congr rfl;intro j _
    ring
  rw [K]
  field_simp [A1] <;>ring
theorem actual_real_upper_jet {N:ℕ}{A:ℝ}(A0:0<A)(B:ℝ)(a:Fin N→ℝ)(H:Function.Injective a)(i:Fin N):
    HasDerivAt (fun t:ℝ↦((-(B:ℂ)/(2*(t:ℂ)))*upperProduct t B a i).re)
      (upperJet A B a i).re A:=by
  have D:HasDerivAt (fun t:ℝ↦Cupper (t:ℂ) B a i) (upperJet A B a i) A:=(upper_deriv A0 B a H i).comp_ofReal
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt A D
#print axioms actual_real_upper_jet
end AdS5CFT4.Localization.RectangleMidpoint
