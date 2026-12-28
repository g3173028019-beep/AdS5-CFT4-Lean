import AdS5CFT4.SUSY.DInstantonEuclideanSlash
import AdS5CFT4.SUSY.DInstantonScalarKSE
import AdS5CFT4.SUSY.SchurIIBTensorSpinor

/-! Actual complexified Euclidean IIB dilatino pair on the
localized D-instanton solution. Both positive Weyl components
are independent after analytic continuation (hep-th/9810128v2
Eqs.2.5,2.10–13), with usual supersymmetry input for vanishing
three-form. The conjugate scalar P₋ is identically zero; P₊
is a nonzero real orthonormal gradient on the stated regular
longitudinally separated locus. Not a Hermitian conjugation or
a Lorentz-real count. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.EuInstanton
open AdS5CFT4.SUSY.EuInstanton
open AdS5CFT4.Localization.DInstantonCoordinates

def coord:I10→I:=Sum.elim (Fin.lastCases (.inr 0) (fun i:Fin 4=>Sum.inl i)) (fun i:Fin 5=>Sum.inr i.succ)
lemma coord_long(i:Fin 4):coord (.inl i.castSucc)=.inl i:=by simp [coord]
def frameScale(L:ℝ)(x:X):ℝ:=sqrt (s x)/L
def pFrame(a x:X)(L g c:ℝ)(i:I10):ℝ:=frameScale L x*dφ a x g c (coord i)
def PpFrame(a x:X)(L g c:ℝ)(i:I10):ℂ:=(frameScale L x:ℂ)*Pplus a x g c (coord i)
def PmFrame(a x:X)(L g c:ℝ)(i:I10):ℂ:=(frameScale L x:ℂ)*Pminus a x g c (coord i)
theorem frame_currents{a x:X}{L g c:ℝ}(Gp:0<g)(Cp:0≤c)(i:I10):
 PpFrame a x L g c i=(pFrame a x L g c i:ℂ) ∧ PmFrame a x L g c i=0:=by
 rw [PpFrame,PmFrame,(measured_currents (a:=a) (x:=x) Gp Cp (coord i)).1,
  (measured_currents (a:=a) (x:=x) Gp Cp (coord i)).2.1]
 simp [pFrame]
lemma pFrame_nonzero{a x:X}{L g c:ℝ}(Lp:0<L)(Gp:0<g)(Cp:0<c)
 (Sa:0<s a)(Sx:0<s x)(Q:AdS5CFT4.Localization.DInstantonCoordinates.q a x≠0)(j:Fin 4)(sep:x (.inl j)≠a (.inl j)):
 pFrame a x L g c≠0:=by
 intro H
 have E:=congrFun H (.inl j.castSucc)
 change frameScale L x*dφ a x g c (coord (.inl j.castSucc))=0 at E
 rw [coord_long] at E
 have K:frameScale L x≠0:=div_ne_zero (sqrt_pos_of_pos Sx).ne' Lp.ne'
 exact (dφ_nonzero_longitudinal Gp Cp Sa Sx Q j sep) ((mul_eq_zero.mp E).resolve_left K)
def Pslash(B:I10→ℂ):M32:=∑i:I10,B i • EΓ i
def deltaPlus(a x:X)(L g c:ℝ)(v:V16):V32:=Complex.I • (Pslash (PpFrame a x L g c) *ᵥ left v)
def deltaMinus(a x:X)(L g c:ℝ)(u:V16):V32:=(-Complex.I) • (Pslash (PmFrame a x L g c) *ᵥ left u)
theorem actual_dilatino{a x:X}{L g c:ℝ}(Gp:0<g)(Cp:0≤c)(u v:V16):
 deltaPlus a x L g c v=Complex.I • (slash (pFrame a x L g c) *ᵥ left v) ∧
 deltaMinus a x L g c u=0:=by
 constructor
 · unfold deltaPlus Pslash slash
   simp_rw [(frame_currents (a:=a) (x:=x) (L:=L) Gp Cp _).1]
 · unfold deltaMinus Pslash
   simp [(frame_currents (a:=a) (x:=x) (L:=L) Gp Cp _).2]
theorem dilatino_exact{a x:X}{L g c:ℝ}(Gp:0<g)(Cp:0≤c)
 (h:pFrame a x L g c≠0)(u v:V16):
 (deltaPlus a x L g c v=0 ∧ deltaMinus a x L g c u=0)↔v=0:=by
 rw [(actual_dilatino (a:=a) (x:=x) (L:=L) Gp Cp u v).1,
   (actual_dilatino (a:=a) (x:=x) (L:=L) Gp Cp u v).2]
 constructor
 · rintro ⟨H,_⟩
   have J:slash (pFrame a x L g c) *ᵥ left v=0:=
    (smul_eq_zero.mp H).resolve_left Complex.I_ne_zero
   have Z: left v=0:=(slash_kernel _ h _).mp J
   ext i
   exact congrFun Z (Sum.inl i)
 · rintro rfl
   simp [left]
abbrev independentPair:=V16×V16
def preserved:Submodule ℂ independentPair where
 carrier:={v|v.2=0}
 zero_mem':=rfl
 add_mem':=by intro x y hx hy;change x.2+y.2=0;rw [show x.2=0 from hx,show y.2=0 from hy,add_zero]
 smul_mem':=by intro r x hx;change r • x.2=0;rw [show x.2=0 from hx,smul_zero]
def keptEquiv:V16≃ₗ[ℂ]preserved where
 toFun u:=⟨(u,0),rfl⟩
 invFun u:=u.val.1
 left_inv _:=rfl
 right_inv u:=Subtype.ext (Prod.ext rfl u.property.symm)
 map_add' u v:=Subtype.ext (Prod.ext rfl (by simp))
 map_smul' r u:=Subtype.ext (Prod.ext rfl (by simp))
theorem selected_complex_count:Module.finrank ℂ preserved=16:=by
 rw [←LinearEquiv.finrank_eq keptEquiv,Module.finrank_pi_fintype]
 norm_num [Fintype.card_prod,Fintype.card_sum]
#print axioms pFrame_nonzero
#print axioms actual_dilatino
#print axioms dilatino_exact
#print axioms selected_complex_count
end AdS5CFT4.SUSY.IIBSpin.EuInstanton
