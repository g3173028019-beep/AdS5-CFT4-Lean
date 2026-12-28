import AdS5CFT4.Gauge.KKNonlinearTInverse
import AdS5CFT4.Moduli.TenS5WarpedHarmonics
noncomputable section
namespace AdS5CFT4.Moduli.GaugeScalarHarmonics
open AdS5CFT4.Gauge.KKNonAbelian
open Matrix Real Finset
open scoped Matrix BigOperators
abbrev P0:=X→ℝ
abbrev Q0:=T→ℝ
def pack (p:P0)(q:Q0):Total→ℝ:=Sum.elim p q
def hor (C:Matrix T X ℝ)(p:P0)(q:Q0):P0:=p-Cᵀ*ᵥq
lemma inv_triangular_action (C:Matrix T X ℝ)(p:P0)(q:Q0):
    (triangularInverse C)ᵀ*ᵥpack p q=pack (hor C p q) q:=by
  unfold triangularInverse triangular pack hor
  rw [Matrix.fromBlocks_transpose,Matrix.fromBlocks_mulVec]
  simp [Function.comp_def,Matrix.transpose_neg,Matrix.neg_mulVec,sub_eq_add_neg]
lemma int_inverse (K:BMat){Δ L:ℝ}(hp:0<Δ)(lp:0<L)(hK:K.det=Δ):
    ((L^2/sqrt Δ)•K)⁻¹=(sqrt Δ/L^2)•K⁻¹:=by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,
     Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by rw [hK];exact hp.ne'))]
  rw [show (L^2/sqrt Δ)*(sqrt Δ/L^2)=1 by field_simp [(sqrt_pos.mpr hp).ne',lp.ne'],one_smul]
lemma adapted_action(g K:BMat)(hg:g.det≠0){Δ L:ℝ}(hp:0<Δ)(lp:0<L)(hK:K.det=Δ)(p:P0)(q:Q0):
    blockAdaptedInverse g K Δ L*ᵥpack p q=
      pack ((sqrt Δ)⁻¹•(g⁻¹*ᵥp)) ((sqrt Δ/L^2)•(K⁻¹*ᵥq)):=by
  unfold blockAdaptedInverse pack
  rw [scaledBase_inverse g hp hg,int_inverse K hp lp hK,Matrix.fromBlocks_mulVec]
  simp [Function.comp_def,Matrix.smul_mulVec]

def kinDensity (g K:BMat)(Δ L:ℝ)(C:Matrix T X ℝ)(p:P0)(q:Q0):ℝ:=
  let G:=warpedBlock g K Δ L C
  sqrt |G.det| * (pack p q ⬝ᵥ (G⁻¹*ᵥpack p q))
/-- True full inverse-metric gradient contraction, retaining the
vertical gradient and the exact non-Abelian gauge cross term. -/
theorem actual_horizontal_kinetic (g K:BMat)(hg:g.det≠0){Δ L:ℝ}(hp:0<Δ)(lp:0<L)(hK:K.det=Δ)
   (C:Matrix T X ℝ)(p:P0)(q:Q0):
   kinDensity g K Δ L C p q=
     L^5*sqrt |g.det| *(hor C p q⬝ᵥ(g⁻¹*ᵥhor C p q))+
     L^3*sqrt |g.det| *Δ*(q⬝ᵥ(K⁻¹*ᵥq)):=by
  let R:=triangularInverse C
  let D:=blockAdaptedInverse g K Δ L
  let v:=pack p q
  let u:=pack (hor C p q) q
  have H:Rᵀ*ᵥv=u:=inv_triangular_action C p q
  have E:v⬝ᵥ((R*D*Rᵀ)*ᵥv)=u⬝ᵥ(D*ᵥu):=by
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
    have J:=Matrix.dotProduct_transpose_mulVec Rᵀ v (D*ᵥ(Rᵀ*ᵥv))
    rw [Matrix.transpose_transpose,H] at J
    rw [H,J,dotProduct_comm]
  unfold kinDensity;dsimp only
  rw [actual_warped_block_volume g K hp hK lp C,actual_warped_block_inverse g K hg hp hK lp C]
  change (L^5*sqrt Δ*sqrt |g.det|)*(v⬝ᵥ((R*D*Rᵀ)*ᵥv))=_
  rw [E]
  change _*(pack (hor C p q) q⬝ᵥ(blockAdaptedInverse g K Δ L*ᵥpack (hor C p q) q))=_
  rw [adapted_action g K hg hp lp hK]
  simp only [pack,sumElim_dotProduct_sumElim,dotProduct_smul,smul_eq_mul]
  field_simp [(sqrt_pos.mpr hp).ne',lp.ne']
  <;> rw [sq_sqrt hp.le] <;> ring

/-- Round frame resolution is the already measured orthonormal
frame sum from KKNonAbelianMetricReadout. It identifies the true
cross term Cᵀ pAngular with the actual infinitesimal internal
SO6 action, including arbitrary angle-dependent scalar data. -/
lemma frame_gauge_cross (B:Conn)(y w:Vec)(V:T→Vec)(μ:X)
    (resolve:∀a:I,(∑i:T,V i a*AdS5CFT4.Gauge.KKNonAbelian.dot (V i) (action (B μ) y))=action (B μ) y a):
    ((gaugeMatrix B y V)ᵀ*ᵥ(fun i=>AdS5CFT4.Gauge.KKNonAbelian.dot (V i) w)) μ=
      AdS5CFT4.Gauge.KKNonAbelian.dot w (action (B μ) y):=by
  unfold Matrix.mulVec dotProduct gaugeMatrix
  simp only [Matrix.transpose_apply]
  have E : (∑i:T,AdS5CFT4.Gauge.KKNonAbelian.dot (V i) (action (B μ) y)*AdS5CFT4.Gauge.KKNonAbelian.dot (V i) w)=
      ∑a:I,w a*(∑i:T,V i a*AdS5CFT4.Gauge.KKNonAbelian.dot (V i) (action (B μ) y)):=by
    let U := fun i:T=>AdS5CFT4.Gauge.KKNonAbelian.dot (V i) (action (B μ) y)
    change (∑i:T,U i*(∑a:I,V i a*w a))=∑a:I,w a*(∑i:T,V i a*U i)
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl;intro a _
    apply sum_congr rfl;intro i _
    ring
  change (∑i:T,AdS5CFT4.Gauge.KKNonAbelian.dot (V i) (action (B μ) y)*AdS5CFT4.Gauge.KKNonAbelian.dot (V i) w)=_
  rw [E];simp_rw [resolve];rfl

section Poly
open MvPolynomial WarpedHarmonics
variable {ι:Type*}[Fintype ι][DecidableEq ι]
def vPoly(B:Matrix ι ι ℝ)(i:ι):P ι:=∑j,C (B i j)*X j
def actionPoly(B:Matrix ι ι ℝ)(F:P ι):P ι:=∑i,vPoly B i*pderiv i F
lemma actual_action_eval(B:Matrix ι ι ℝ)(F:P ι)(y:ι→ℝ):
    eval y (actionPoly B F)=∑i,(B*ᵥy) i*eval y (pderiv i F):=by
  simp [actionPoly,vPoly,Matrix.mulVec,dotProduct]
lemma vPoly_deriv(B:Matrix ι ι ℝ)(i:ι):pderiv i (vPoly B i)=C (B i i):=by
  simp [vPoly,map_sum,pderiv_C_mul,pderiv_X,Pi.single_apply,mul_ite]
/-- Rotational gauge vector preserves original round measure. At
unit y ambient trace equals round tangent trace since B is skew
and yᵀBy=0 (genuine generator_tangent earlier). -/
theorem actual_gauge_divergence (B:Matrix ι ι ℝ)(sk:∀i j,B i j= -B j i)(F:P ι):
    (∑ i,pderiv i (vPoly B i*F))=actionPoly B F:=by
  have E(i:ι):B i i=0:=by linarith [sk i i]
  simp [pderiv_mul,vPoly_deriv,E,actionPoly]

theorem actual_gauge_rotation (B:Matrix ι ι ℝ)(sk:∀i j,B i j= -B j i)(F:P ι):
    actionPoly B F=C (1/2:ℝ)*∑i,∑j,C (B i j)*rot i j F:=by
  have E:actionPoly B F=∑i,∑j,C (B i j)*(X j*pderiv i F):=by
    unfold actionPoly vPoly
    simp_rw [sum_mul,mul_assoc]
  have S:(∑i,∑j,C (B i j)*(X i*pderiv j F))= -(∑i,∑j,C (B i j)*(X j*pderiv i F)):=by
    conv_lhs=>rw [sum_comm]
    rw [←sum_neg_distrib]
    apply sum_congr rfl;intro i _
    rw [←sum_neg_distrib];apply sum_congr rfl;intro j _
    rw [sk j i,map_neg,neg_mul]
  rw [E]
  simp_rw [rot,mul_sub,sum_sub_distrib]
  rw [S,sub_neg_eq_add,←two_mul,←mul_assoc]
  have z:C (1/2:ℝ)*(2:P ι)=1:=by
    rw [show (2:P ι)=C (2:ℝ) from (map_ofNat (C:ℝ→+*P ι) 2).symm,←map_mul];norm_num
  rw [z,one_mul]
lemma gauge_preserves_degree (B:Matrix ι ι ℝ)(sk:∀i j,B i j= -B j i)(F:P ι)(k:ℕ)
    (h:F.IsHomogeneous k)(hf:flatLap F=0):
    (actionPoly B F).IsHomogeneous k ∧ flatLap (actionPoly B F)=0:=by
  rw [actual_gauge_rotation B sk F]
  constructor
  · apply IsHomogeneous.C_mul
    apply IsHomogeneous.sum;intro i _
    apply IsHomogeneous.sum;intro j _
    exact (rot_homogeneous i j F k h).C_mul _
  · simp only [lap_C,lap_sum]
    simp_rw [lap_rot,hf];simp [rot]
def horizontalPoly (B:Matrix ι ι ℝ)(F extJet:P ι):P ι:=extJet-actionPoly B F
lemma true_horizontal_degree (B:Matrix ι ι ℝ)(sk:∀i j,B i j= -B j i)(F extJet:P ι)(k:ℕ)
    (h:F.IsHomogeneous k)(hf:flatLap F=0)(hx:extJet.IsHomogeneous k)(hxf:flatLap extJet=0):
    (horizontalPoly B F extJet).IsHomogeneous k ∧ flatLap (horizontalPoly B F extJet)=0:=by
  obtain ⟨A,H⟩:=gauge_preserves_degree B sk F k h hf
  refine ⟨hx.sub A,?_⟩;rw [horizontalPoly,lap_sub,hxf,H,sub_self]
/-- Exact angular polynomial sectors of the linear minimally coupled
KG after the true horizontal kinetic is converted to divergence.
Jμ is the external weighted horizontal flux. Jμ' is the corresponding
actual external derivative jet; no assumption on commutation of B's.
The diagonal T angular term is independently verified. -/
def covWave (B:X→Matrix ι ι ℝ)(t:V ι)(F:P ι)(J dJ:X→P ι)(a:ℝ):P ι:=
    (∑μ,horizontalPoly (B μ) (J μ) (dJ μ))+C a*polyDiv t F

theorem selected_covWave_closed (B:X→Matrix ι ι ℝ)(sk:∀μ i j,B μ i j= - B μ j i)
   (t:V ι)(F:P ι)(J dJ:X→P ι)(a:ℝ)(k:ℕ)(h:F.IsHomogeneous k)(hf:flatLap F=0)
   (hJ:∀μ,(J μ).IsHomogeneous k)(hJf:∀μ,flatLap (J μ)=0)
   (hd:∀μ,(dJ μ).IsHomogeneous k)(hdf:∀μ,flatLap (dJ μ)=0):
   (covWave B t F J dJ a).IsHomogeneous k ∧ flatLap (covWave B t F J dJ a)=0:=by
  have A(μ:X):=(true_horizontal_degree (B μ) (sk μ) (J μ) (dJ μ) k (hJ μ) (hJf μ) (hd μ) (hdf μ))
  obtain ⟨H,L⟩:=actual_degree_closed t F k h hf
  constructor
  · unfold covWave;apply IsHomogeneous.add
    · apply IsHomogeneous.sum;intro μ _;exact (A μ).1
    · exact H.C_mul _
  · unfold covWave
    have E(U V:P ι):flatLap (U+V)=flatLap U+flatLap V:=by simp [flatLap,sum_add_distrib]
    rw [E,lap_sum,lap_C,L,mul_zero,add_zero]
    apply sum_eq_zero;intro μ _;exact (A μ).2
end Poly
#print axioms actual_horizontal_kinetic
#print axioms frame_gauge_cross
#print axioms actual_gauge_divergence
#print axioms actual_gauge_rotation
#print axioms selected_covWave_closed
end AdS5CFT4.Moduli.GaugeScalarHarmonics
