import AdS5CFT4.Moduli.TenS5TensorMatterJet
import AdS5CFT4.Moduli.TenS5TensorBianchiSource
/-! Genuine singlet axiodilaton response at quadratic order in retained six complex tensors. 1506.01385v2 Eq5.18, actual C2=Y_i B_i with physical scale absorbed. For τ=i use G=F−iH, G_(3,0)=−i(TY)_i *_5 B_i/L. Source uses unbarred G·G. Standard real IIB equations 1003.5642 App.A.7,A.9 imply □δτ+i G·G/12=0 where G·G is the raw ordered component contraction, δτ=δχ−iδφ. Previous verified singlet scalar operator □10=Δ⁻¹/²□5 on fixed warped background, no arbitrary truncation/backreaction claim. -/
noncomputable section
namespace AdS5CFT4.Moduli.TensorTauSource
open Matrix Finset Real AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli.S5TensorMatterJet (actual_Q_coords)
open AdS5CFT4.Moduli.TensorBianchiSource (pairs esign)
open AdS5CFT4.Protected.KK.ThreeForm (Idx Slot signA)
open scoped Matrix BigOperators
abbrev Two:=Slot→ℂ
def triples:Finset Slot:=univ.filter (fun I=>I.card=3)
def cemb:Slot↪Slot:=⟨compl,compl_injective⟩
set_option maxRecDepth 5000 in
lemma actual_complements:pairs.map cemb=triples:=by decide
set_option maxRecDepth 5000 in
lemma actual_star_sign : ∀I:Slot,I.card=2→esign Iᶜ*signA I*signA I= -esign I:=by decide
def star3(B:Two)(J:Slot):ℂ:=(signA Jᶜ:ℂ)*B Jᶜ
def pair2(A B:Two):ℂ:=∑I∈pairs,(esign I:ℂ)*A I*B I
def pair3Star(A B:Two):ℂ:=∑J∈triples,(esign J:ℂ)*star3 A J*star3 B J
/-- Lorentzian Hodge is anti-isometric for the actual unbarred bilinear. Ordered 3! and 2! slot multiplicities enter in the physical source below. -/
lemma actual_star_pair(A B:Two):pair3Star A B= -pair2 A B:=by
 unfold pair3Star pair2
 rw [←actual_complements,Finset.sum_map,←Finset.sum_neg_distrib]
 apply sum_congr rfl;intro I h
 change (esign Iᶜ:ℂ)*star3 A Iᶜ*star3 B Iᶜ= -((esign I:ℂ)*A I*B I)
 simp only [star3,compl_compl]
 have D:(esign Iᶜ:ℂ)*(signA I:ℂ)*(signA I:ℂ)= -(esign I:ℂ):=by exact_mod_cast actual_star_sign I ((mem_filter.mp h).2)
 calc _=((esign Iᶜ:ℂ)*(signA I:ℂ)*(signA I:ℂ))*A I*B I:=by ring
      _=_:=by rw [D];ring
variable {ι:Type*}[Fintype ι][DecidableEq ι]
/-- Genuine (3,0) and (2,1) tensor source components. δ=√Δ. First coefficient 3!=6, second 3 placements×2!=6. G_(3,0) includes (−i/L), squared here without complex conjugation. -/
def rawTerm(L δ:ℝ)(T:PMat ι)(y:ι→ℝ)(B:ι→Two)(i j:ι):ℂ:=
 ((6*(T*ᵥy) i*(T*ᵥy) j/δ^3:ℝ):ℂ)*(-Complex.I/(L:ℂ))^2*pair3Star (B i) (B j)+
 ((6*tangentQ T y i j/(δ*L^2):ℝ):ℂ)*pair2 (B i) (B j)
lemma actual_term {L δ:ℝ}(lp:0<L)(dp:0<δ)(T:PMat ι)(y:ι→ℝ)(hδ:δ^2=qWarp T y)(B:ι→Two)(i j:ι):
 rawTerm L δ T y B i j=((6*T i j/(δ*L^2):ℝ):ℂ)*pair2 (B i) (B j):=by
 unfold rawTerm
 rw [actual_star_pair,div_pow,neg_sq,Complex.I_sq,actual_Q_coords]
 push_cast
 have H:(δ:ℂ)^2=(qWarp T y:ℂ):=by exact_mod_cast hδ
 rw [←H]
 have H1:(δ:ℂ)≠0:=by exact_mod_cast dp.ne'
 have H2:(L:ℂ)≠0:=by exact_mod_cast lp.ne'
 field_simp [H1,H2] <;>ring
def flavor(T:PMat ι)(B:ι→Two):ℂ:=∑i:ι,∑j:ι,(T i j:ℂ)*pair2 (B i) (B j)
def rawSource(L δ:ℝ)(T:PMat ι)(y:ι→ℝ)(B:ι→Two):ℂ:=∑i:ι,∑j:ι,rawTerm L δ T y B i j
theorem actual_tau_source {L δ:ℝ}(lp:0<L)(dp:0<δ)(T:PMat ι)(y:ι→ℝ)(hδ:δ^2=qWarp T y)(B:ι→Two):
 rawSource L δ T y B=((6/(δ*L^2):ℝ):ℂ)*flavor T B:=by
 unfold rawSource flavor
 simp only [mul_sum]
 apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
 rw [actual_term lp dp T y hδ B]
 push_cast;ring
/-- The physical quadratic singlet equation in τ itself, residual form. The factor δ⁻¹ is the actual prior singlet wave-operator warp. ell5=□5 δτ (δτ=δχ−iδφ). -/
theorem actual_tau_equation {L δ:ℝ}(lp:0<L)(dp:0<δ)(T:PMat ι)(y:ι→ℝ)(hδ:δ^2=qWarp T y)(B:ι→Two)(ell5:ℂ):
 (δ:ℂ)⁻¹*ell5+Complex.I*rawSource L δ T y B/12=(δ:ℂ)⁻¹*(ell5+Complex.I*flavor T B/(2*(L:ℂ)^2)):=by
 rw [actual_tau_source lp dp T y hδ B]
 push_cast
 have H1:(δ:ℂ)≠0:=by exact_mod_cast dp.ne'
 have H2:(L:ℂ)≠0:=by exact_mod_cast lp.ne'
 field_simp [H1,H2] <;>ring
#print axioms actual_complements
#print axioms actual_star_sign
#print axioms actual_star_pair
#print axioms actual_tau_source
#print axioms actual_tau_equation
end AdS5CFT4.Moduli.TensorTauSource
