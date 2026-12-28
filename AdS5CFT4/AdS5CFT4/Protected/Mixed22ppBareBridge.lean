import AdS5CFT4.Protected.Mixed22ppSourceBridge
import AdS5CFT4.Protected.MixedChannelsDomains

/-! Identify every algebraic bare coefficient used by SourceBridge
with the individually kernel-checked physical Witten profiles.
The independent strict strips are retained as explicit hypotheses;
this bridges actual real transforms to the rational representatives,
rather than erroneously demanding a single common Mellin strip. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedQuartic.SourceBridge
open Real MeasureTheory
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Mandelstam
open AdS5CFT4.Protected.Witten.VectorExchange.Mixed.MellinRead (C0 dab dac dae dbe)
open scoped Topology

def a(q:Mandelstam):ℝ:=(4-q.S)/2
def b(q:Mandelstam):ℝ:=(2*q.p-q.S)/2
def c(q:Mandelstam):ℝ:=(q.p+2-q.T)/2
def d(q:Mandelstam):ℝ:=(q.p+2-q.U)/2
lemma slot_sum(q:Mandelstam):a q+c q+d q=2 ∧ b q=a q+q.p-2:=by
 unfold a b c d Mandelstam.p
 exact ⟨by linarith [q.sum],by ring⟩

theorem s_scalar_actual(q:Mandelstam)(h:q.sDomain):Pair22.bareAmplitude q.p q.S=sScalarBare q.p (a q):=by
 unfold Pair22.bareAmplitude sScalarBare C0 a
 rw [show (4-q.S)/2-1=(2-q.S)/2 by ring]
 simp only [div_eq_mul_inv,mul_inv_rev,inv_inv];ring

theorem s_vector_actual(q:Mandelstam)(h:q.sDomain):
 Pair22.vectorAmplitude (q.pair22 h)=sVectorBare q.p (a q) (c q) (d q):=by
 unfold Pair22.vectorAmplitude Pair22.x Pair22.y Pair22.d sVectorBare a c d pair22
 dsimp only
 rw [show (4-q.S)/2-1=(2-q.S)/2 by ring]
theorem s_tensor_actual(q:Mandelstam)(h:q.sDomain):
 Pair22.tensorAmplitude (q.pair22 h)=sTensorBare q.p (a q) (c q) (d q):=by
 unfold Pair22.tensorAmplitude Pair22.x Pair22.y Pair22.d sTensorBare a c d pair22
 dsimp only
 rw [show (4-q.S)/2-1=(2-q.S)/2 by ring]
 have E:(2-q.S)/2+1=(4-q.S)/2:=by ring
 rw [E]

theorem t_scalar_actual(q:Mandelstam)(h:q.tDomain):
 Mixed.scalarAmplitude (q.pair2pT h)=tScalarBare q.p (c q):=by
 unfold Mixed.scalarAmplitude tScalarBare c pair2pT Mixed.PhysicalStrip.p Mandelstam.p
 dsimp only
 have E:((q.n:ℝ)+2+2-q.T)/2-1=(((q.n:ℝ)+2)-q.T)/2:=by ring
 rw [E]
 simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
 ring

theorem t_vector_actual(q:Mandelstam)(h:q.tDomain):
 Mixed.vectorReal (q.pair2pT h)=tVectorBare q.p (a q) (c q) (d q):=by
 rw [Mixed.actual_vector_polynomial]
 unfold tVectorBare a c d pair2pT Mixed.PhysicalStrip.p Mandelstam.p
 dsimp only
 have H:(q.n:ℝ)+2-q.T≠0:=by have V:=h.1;unfold Mandelstam.p at V;linarith
 have P:(q.n:ℝ)+2≠0:=by positivity
 have E:((q.n:ℝ)+2+2-q.T)/2-1=(((q.n:ℝ)+2)-q.T)/2:=by ring
 rw [E]
 field_simp [H,P] <;>ring

theorem t_tensor_actual(q:Mandelstam)(h:q.tDomain):
 Mixed.tensorReal (q.pair2pT h)=tTensorBare q.p (a q) (b q) (c q) (d q):=by
 rw [Mixed.actual_tensor_polynomial]
 unfold tTensorBare FullRational.numerator Witten.Graviton.MixedTensor.MellinRead.numerator dab dac dae dbe
 unfold a b c d pair2pT Mixed.PhysicalStrip.p Mandelstam.p
 dsimp only
 have H:(q.n:ℝ)+2-q.T≠0:=by have V:=h.1;unfold Mandelstam.p at V;linarith
 have E:((q.n:ℝ)+2+2-q.T)/2-1=(((q.n:ℝ)+2)-q.T)/2:=by ring
 rw [E]
 simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
 ring

-- The third pairing is the literal interchange of the two massive
-- points, whose invariant T and U are exchanged, not a new source.
def swapTU(q:Mandelstam):Mandelstam:=⟨q.n,q.S,q.U,q.T,by linarith [q.sum]⟩
lemma swap_domain(q:Mandelstam)(h:q.uDomain):(swapTU q).tDomain:=h

theorem u_scalar_actual(q:Mandelstam)(h:q.uDomain):
 Mixed.scalarAmplitude (q.pair2pU h)=tScalarBare q.p (d q):=
 t_scalar_actual (swapTU q) (swap_domain q h)
theorem u_vector_actual(q:Mandelstam)(h:q.uDomain):
 Mixed.vectorReal (q.pair2pU h)=tVectorBare q.p (a q) (d q) (c q):=
 t_vector_actual (swapTU q) (swap_domain q h)
theorem u_tensor_actual(q:Mandelstam)(h:q.uDomain):
 Mixed.tensorReal (q.pair2pU h)=tTensorBare q.p (a q) (b q) (d q) (c q):=
 t_tensor_actual (swapTU q) (swap_domain q h)

def normalizedLabels(p sig tau:ℝ):Pair22.Quartic.Coefficients:=⟨
 FullRational.L sig tau,FullRational.L tau sig,FullRational.L tau sig,FullRational.L sig tau,
 FullRational.M p sig tau,FullRational.M p tau sig,FullRational.M p tau sig,FullRational.M p sig tau⟩

theorem contact_bare_actual(q:Mandelstam)(h:q.sDomain)(sig tau:ℝ):
 Pair22.Quartic.contactAmplitude q.n (normalizedLabels q.p sig tau) (q.pair22 h)=
 C0 q.p*(4*q.p*(FullRational.L sig tau+FullRational.L tau sig)+
 2*(FullRational.M q.p sig tau+FullRational.M q.p tau sig)-
 4*q.p*(FullRational.L sig tau*c q+FullRational.L tau sig*d q)):=by
 unfold Pair22.Quartic.contactAmplitude Pair22.Quartic.baseCoeff Pair22.x Pair22.y pair22 normalizedLabels c d
 change _=_
 have E:Witten.Graviton.MixedTensor.pval q.n=q.p:=rfl
 rw [E];ring

#print axioms s_scalar_actual
#print axioms t_vector_actual
#print axioms t_tensor_actual
#print axioms u_tensor_actual
#print axioms contact_bare_actual
end AdS5CFT4.Protected.MixedQuartic.SourceBridge
