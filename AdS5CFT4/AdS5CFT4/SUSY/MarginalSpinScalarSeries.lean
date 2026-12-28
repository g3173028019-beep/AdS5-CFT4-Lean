import AdS5CFT4.SUSY.MarginalSpinProjection
/-! Exact reindexing of the two measured sine-frequency diagonals.
The resulting projected conformal family is the scalar level
ℓ+2n tower, with manifestly nonnegative actual coefficients. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Filter
open scoped Classical Topology

def selectMass(d:Packet)(r:ℝ)(k:ℕ)(p:ℕ×ℕ):ℝ:=
 if p.2=p.1+k then pairMass d r p else 0
lemma selectMass_nonneg(d:Packet){r:ℝ}(hr:0≤r)(k:ℕ)(p:ℕ×ℕ):0≤selectMass d r k p:=by
 unfold selectMass;split <;>simp [pairMass_nonneg d hr p]
lemma selectMass_le(d:Packet){r:ℝ}(hr:0≤r)(k:ℕ)(p:ℕ×ℕ):selectMass d r k p≤pairMass d r p:=by
 unfold selectMass;split <;>simp [pairMass_nonneg d hr p]
lemma selectMass_summable(d:Packet){r:ℝ}(hr:0≤r)(hr1:r<1)(k:ℕ):Summable (selectMass d r k):=
 (pairMass_summable d hr hr1).of_nonneg_of_le (selectMass_nonneg d hr k) (selectMass_le d hr k)

lemma selectMass_row(d:Packet)(r:ℝ)(k i:ℕ):
 (∑'j:ℕ,selectMass d r k (i,j))=pairMass d r (i,i+k):=by
 unfold selectMass
 simp only
 simp [tsum_ite_eq]
lemma actual_select_sum(d:Packet){r:ℝ}(hr:0≤r)(hr1:r<1)(k:ℕ):
 Summable (fun i:ℕ=>pairMass d r (i,i+k))∧
 (∑'p:ℕ×ℕ,selectMass d r k p)=∑'i:ℕ,pairMass d r (i,i+k):=by
 have S:=selectMass_summable d hr hr1 k
 have H:∀p,0≤selectMass d r k p:=selectMass_nonneg d hr k
 obtain ⟨A,B⟩:=(summable_prod_of_nonneg H).1 S
 refine ⟨?_,?_⟩
 · simpa only [selectMass_row] using B
 · rw [S.tsum_prod' A]
   exact tsum_congr (selectMass_row d r k)
lemma signedMass_split(d:Packet)(r:ℝ)(p:ℕ×ℕ):
 pairMass d r p*signedPick d p=selectMass d r d.spin p-selectMass d r (d.spin+2) p:=by
 unfold signedPick selectMass
 by_cases H:p.2=p.1+d.spin
 · have J:p.2≠p.1+(d.spin+2):=by omega
   simp [H,J]
 · by_cases J:p.2=p.1+d.spin+2
   · have T:p.2=p.1+(d.spin+2):=by omega
     simp [H,J,T,Nat.add_assoc]
   · have T:p.2≠p.1+(d.spin+2):=by omega
     simp [H,J,T,Nat.add_assoc]
def directRad(d:Packet)(r:ℝ)(n:ℕ):ℝ:=direct d n*r^(2*n+d.spin)
def subtractRad(d:Packet)(r:ℝ)(n:ℕ):ℝ:=subtract d n*r^(2*n+d.spin)
def scalarRad(d:Packet)(r:ℝ)(n:ℕ):ℝ:=scalarCoeff d n*r^(2*n+d.spin)
lemma directRad_read(d:Packet)(r:ℝ)(n:ℕ):
 pairMass d r (n,n+d.spin)=directRad d r n:=by
 unfold pairMass directRad direct
 rw [show n+(n+d.spin)=2*n+d.spin by omega]
lemma subtractRad_read(d:Packet)(r:ℝ)(n:ℕ):
 pairMass d r (n,n+(d.spin+2))=subtractRad d r (n+1):=by
 unfold pairMass subtractRad
 change A d n*B d (n+(d.spin+2))*r^(n+(n+(d.spin+2)))=
      A d n*B d (n+d.spin+2)*r^(2*(n+1)+d.spin)
 rw [show n+(d.spin+2)=n+d.spin+2 by omega,show n+(n+d.spin+2)=2*(n+1)+d.spin by omega]
lemma subtractRad_zero(d:Packet)(r:ℝ):subtractRad d r 0=0:=by simp [subtractRad,subtract]
lemma scalarRad_split(d:Packet)(r:ℝ)(n:ℕ):scalarRad d r n=directRad d r n-subtractRad d r n:=by
 unfold scalarRad scalarCoeff directRad subtractRad;ring

theorem actual_scalar_series_read(d:Packet){r:ℝ}(hr:0<r)(hr1:r<1):
 Summable (scalarRad d r)∧projectedDO d r=r^d.dim*∑'n:ℕ,scalarRad d r n:=by
 obtain ⟨P,I⟩:=actual_select_sum d hr.le hr1 d.spin
 obtain ⟨Q,J⟩:=actual_select_sum d hr.le hr1 (d.spin+2)
 simp_rw [directRad_read] at P I
 simp_rw [subtractRad_read] at Q J
 have T:Summable (subtractRad d r):=(summable_nat_add_iff 1).1 Q
 have S:Summable (scalarRad d r):=(P.sub T).congr (fun n=>(scalarRad_split d r n).symm)
 refine ⟨S,?_⟩
 rw [actual_projectedDO_pair_read d hr hr1]
 simp_rw [signedMass_split]
 rw [(selectMass_summable d hr.le hr1 _).tsum_sub (selectMass_summable d hr.le hr1 _),I,J]
 have N:(∑'n:ℕ,subtractRad d r (n+1))=∑'n:ℕ,subtractRad d r n:=by
   have H:=T.tsum_eq_zero_add
   rw [subtractRad_zero,zero_add] at H
   exact H.symm
 rw [N,←P.tsum_sub T]
 exact congrArg (fun v:ℝ=>r^d.dim*v) (tsum_congr (fun n=>(scalarRad_split d r n).symm))
#print axioms actual_scalar_series_read
end AdS5CFT4.SUSY.MarginalSpin
