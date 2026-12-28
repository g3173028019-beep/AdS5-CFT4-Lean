import AdS5CFT4.Moduli.TenS5ScalarBianchiEuler
import AdS5CFT4.Protected.IIBThreeFormHodge
/-! 1506.01385v2 §5.2 Eq5.18, physical external two-form scale absorbed: C2=Y_i V_i, B_NS=Y_i U_i at tau=i. d(V-iU)=-i T*(V-iU)/L, so dU=T*V/L, dV=-T*U/L. Standard signed IIB Bianchi dF5=H3∧F3. The actual (5,1) wedge comprises Y_i[dU_i∧V_j−U_j∧dV_i]∧dY_j: crossing the internal one-form past external three gives the minus. Both resulting 3∧2 and 2∧3 Hodge pairings have identical orientation. This is selected projected source with previous SL6 F5 LHS supplied; not full E6 uplift or proof omitted matter is absent. -/
noncomputable section
namespace AdS5CFT4.Moduli.TensorBianchiSource
open Matrix Finset Real AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli.ScalarBianchiEuler
open AdS5CFT4.Protected.KK.ThreeForm (Idx Slot sort5 signA)
open scoped Matrix BigOperators
abbrev Two:=Slot→ℝ
def pairs:Finset Slot:=univ.filter (fun I=>I.card=2)
def esign(I:Slot):ℤ:=if (0:Idx)∈I then -1 else 1
set_option maxRecDepth 6000 in
theorem actual_hodge_wedge_sign : ∀I:Slot,I.card=2→sort5 Iᶜ I*signA I=esign I:=by decide
/-- Actual top-form coefficient of (*u)∧v in external orthonormal frame. -/
def rawWedge(u v:Two):ℝ:=∑I∈pairs,(sort5 Iᶜ I:ℝ)*(signA I:ℝ)*u I*v I
def pair(u v:Two):ℝ:=∑I∈pairs,(esign I:ℝ)*u I*v I
lemma actual_wedge(u v:Two):rawWedge u v=pair u v:=by
 unfold rawWedge pair;apply sum_congr rfl;intro I h
 have A:((sort5 Iᶜ I:ℤ):ℝ)*(signA I:ℝ)=(esign I:ℝ):=by exact_mod_cast actual_hodge_wedge_sign I ((mem_filter.mp h).2)
 rw [A]
lemma pair_sym(u v:Two):pair u v=pair v u:=by
 unfold pair;apply sum_congr rfl;intro I _;ring
variable {ι:Type*}[Fintype ι][DecidableEq ι]
def rawK(U V:ι→Two):PMat ι:=fun j k=>rawWedge (V k) (V j)+rawWedge (U k) (U j)
def K(U V:ι→Two):PMat ι:=fun j k=>pair (U j) (U k)+pair (V j) (V k)
lemma actual_K(U V:ι→Two):rawK U V=K U V:=by
 ext j k;simp only [rawK,K,actual_wedge]
 rw [pair_sym (V k) (V j),pair_sym (U k) (U j),add_comm]
lemma actual_K_symmetric(U V:ι→Two):(K U V)ᵀ=K U V:=by
 ext j k;simp only [Matrix.transpose_apply,K,pair_sym (U k) (U j),pair_sym (V k) (V j)]
/-- Literally the finite sum Σ_jki w_j Y_i T_ik [(*V_k)∧V_j + (*U_k)∧U_j]/L after the actual first-order equations. -/
def raw51(L:ℝ)(T:PMat ι)(U V:ι→Two)(y w:ι→ℝ):ℝ:=(w⬝ᵥ((rawK U V*Tᵀ)*ᵥy))/L
theorem actual_source(L:ℝ)(T:PMat ι)(hs:Tᵀ=T)(U V:ι→Two)(y w:ι→ℝ):raw51 L T U V y w=(w⬝ᵥ((K U V*T)*ᵥy))/L:=by rw [raw51,actual_K,hs]
/-- Full selected scalar row, subtract actual RR source. The coefficient agrees with variation of the 5d mass term −T_ij K_ij/(2L²), in this physical C2 normalization. -/
theorem actual_sourced_scalar_row {L:ℝ}(lp:0<L)(T:PMat ι)(hs:Tᵀ=T)(hn:T.det≠0)
 (P DP:Ext→PMat ι)(F:Ext→Ext→PMat ι)(hf:∀i j,(F i j)ᵀ= -F i j)(U V:ι→Two)(y w:ι→ℝ):
 rawBianchi L T P DP F y w-raw51 L T U V y w=
 (2*L)*(w⬝ᵥ(((euler5 L T P DP F-(2*L^2)⁻¹•K U V)*T)*ᵥy)):=by
 rw [actual_Bianchi_row L T hs P DP F hf,actual_rightEuler lp T hn P DP F,actual_source L T hs U V]
 simp only [Matrix.sub_mul,Matrix.smul_mul,Matrix.sub_mulVec,dotProduct_sub,pair_scale]
 field_simp [lp.ne'] <;>ring
#print axioms actual_hodge_wedge_sign
#print axioms actual_wedge
#print axioms actual_K_symmetric
#print axioms actual_source
#print axioms actual_sourced_scalar_row
end AdS5CFT4.Moduli.TensorBianchiSource
