import AdS5CFT4.Moduli.TenS5ChiralUniversalGaugeAction
noncomputable section
namespace AdS5CFT4.Moduli.ChiralUniversalMixed
open Finset AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralHermitianGram
open AdS5CFT4.Moduli.ChiralHermitianHessian (alpha_first alpha_last beta_first beta_last pair_double)
open scoped BigOperators
/-- Actual ambient Hermitian ordered real component norm; actual
measured radial norm half this ambient norm, standard reduced
action factor −1/2 gives −1/4 on ambient form basis. -/
def ambientNorm(F G:ThreeR):ℝ:=(∑a:Axis,∑b:Axis,∑c:Axis,((F a b c)^2+(G a b c)^2))/6
def baseNorm(B:AData):ℝ:=ambientNorm (alpha B) (beta B)
def rotNorm(A:AData)(p q:Axis):ℝ:=ambientNorm (lie (alpha A) p q) (lie (beta A) p q)
def kinPath(A B:AData)(p q:Axis)(s:ℝ):ℝ:= -ambientNorm (fun a b c=>alpha B a b c-s*lie (alpha A) p q a b c) (fun a b c=>beta B a b c-s*lie (beta A) p q a b c)/4
def ambientBilin(F G U V:ThreeR):ℝ:=(∑a:Axis,∑b:Axis,∑c:Axis,(F a b c*U a b c+G a b c*V a b c))/6
lemma actual_norm_path(F G U V:ThreeR)(s:ℝ):
 ambientNorm (fun a b c=>F a b c-s*U a b c) (fun a b c=>G a b c-s*V a b c)=ambientNorm F G-2*s*ambientBilin F G U V+s^2*ambientNorm U V:=by
 unfold ambientNorm ambientBilin
 have E (a b c:Axis):(F a b c-s*U a b c)^2+(G a b c-s*V a b c)^2=
   ((F a b c)^2+(G a b c)^2)-2*s*(F a b c*U a b c+G a b c*V a b c)+s^2*((U a b c)^2+(V a b c)^2):=by ring
 change ((∑a:Axis,∑b:Axis,∑c:Axis,((F a b c-s*U a b c)^2+(G a b c-s*V a b c)^2))/6)=_
 have J:(∑a:Axis,∑b:Axis,∑c:Axis,((F a b c-s*U a b c)^2+(G a b c-s*V a b c)^2))=
   ∑a:Axis,∑b:Axis,∑c:Axis,(((F a b c)^2+(G a b c)^2)-2*s*(F a b c*U a b c+G a b c*V a b c)+s^2*((U a b c)^2+(V a b c)^2)):=by
   apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _;apply sum_congr rfl;intro c _;exact E a b c
 rw [J]
 simp only [sum_sub_distrib,sum_add_distrib,←mul_sum]
 ring
lemma actual_bilin_action(A B:AData)(p q:Axis):ambientBilin (alpha B) (beta B) (lie (alpha A) p q) (lie (beta A) p q)=ambientAction A B p q:=by
 unfold ambientBilin ambientAction actionPair;simp_rw [sum_add_distrib];ring
lemma actual_kin_path(A B:AData)(p q:Axis)(s:ℝ):kinPath A B p q s= -(baseNorm B-2*s*ambientAction A B p q+s^2*rotNorm A p q)/4:=by
 unfold kinPath baseNorm rotNorm;rw [actual_norm_path,actual_bilin_action]
lemma scalar_quad_jet(b c d:ℝ):HasDerivAt (fun s:ℝ=> -(b-2*s*c+s^2*d)/4) (c/2) 0:=by
 have D:=((((hasDerivAt_id' (0:ℝ)).mul_const (-2*c)).const_add b).add ((hasDerivAt_pow 2 (0:ℝ)).mul_const d)).neg.div_const 4
 convert D using 1
 · funext s;simp <;>ring
 · norm_num <;>ring
theorem actual_gauge_variation(A B:AData)(p q:Axis):HasDerivAt (kinPath A B p q) (skewJ A B q p) 0:=by
 have E:kinPath A B p q=fun s=> -(baseNorm B-2*s*ambientAction A B p q+s^2*rotNorm A p q)/4:=funext fun s=>actual_kin_path A B p q s
 have H:skewJ A B q p=ambientAction A B p q/2:=by unfold skewJ;rw [actual_ambientAction]
 rw [E,H];exact scalar_quad_jet (baseNorm B) (ambientAction A B p q) (rotNorm A p q)
#print axioms actual_norm_path
#print axioms actual_kin_path
#print axioms actual_gauge_variation
end AdS5CFT4.Moduli.ChiralUniversalMixed
