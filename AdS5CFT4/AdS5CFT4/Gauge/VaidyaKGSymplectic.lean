import AdS5CFT4.Gauge.VaidyaKGEquation
/-! True Klein–Gordon symplectic current for two solutions of the
same Fourier-amplitude equation on time dependent Vaidya. First
contract the actual two standing-wave species with the original
inverse and volume. The local divergence equals Φ E(Ψ)−Ψ E(Φ)
with actual coordinate derivatives; shell continuity of its time
component needs only the proved Φ and Φ_r matches. -/
noncomputable section
namespace AdS5CFT4.Gauge.VaidyaKG
open Real Matrix
open AdS5CFT4.Gauge.CartanChiral (Idx)
open AdS5CFT4.Gauge.Vaidya (f fr f_r)
def symV (L r p q b β:ℝ):ℝ:=weight L r*(p*β-q*b)
def symR (L m r p q a α b β:ℝ):ℝ:=
  weight L r*(p*α-q*a+f L m r*(p*β-q*b))
def rawSym (L m r p q:ℝ)(u w:Idx→ℝ)(i:Idx):ℝ:=
  sqrt (-(g L m r).det)*(∑j:Idx,gi L m r i j*(p*w j-q*u j))
theorem original_symplectic {L m r:ℝ}(lp:0<L)(rp:0<r)(k x p q a α b β:ℝ)(i:Idx):
    rawSym L m r (p*cos (k*x)) (q*cos (k*x)) (cosJet p a b k x) (cosJet q α β k x) i+
      rawSym L m r (p*sin (k*x)) (q*sin (k*x)) (sinJet p a b k x) (sinJet q α β k x) i=
        if i=0 then symV L r p q b β else if i=1 then symR L m r p q a α b β else 0:=by
  unfold rawSym symV symR
  rw [actual_volume lp rp]
  simp_rw [actual_gi]
  have E:cos (k*x)^2+sin (k*x)^2=1:=cos_sq_add_sin_sq _
  fin_cases i <;>norm_num [Fin.sum_univ_succ,cosJet,sinJet]
  · linear_combination weight L r*(p*β-q*b)*E
  · linear_combination weight L r*(p*α-q*a+f L m r*(p*β-q*b))*E
  all_goals ring
def symVD (L r p q a α b β c γ:ℝ):ℝ:=
  weight L r*(a*β-α*b+p*γ-q*c)
def symRD (L m r p q a α b β c γ d δ:ℝ):ℝ:=
  weightD L r*(p*α-q*a+f L m r*(p*β-q*b))+
    weight L r*(b*α-β*a+p*γ-q*c+fr L m r*(p*β-q*b)+f L m r*(p*δ-q*d))
theorem actual_symV_jet {L r v a α c γ:ℝ}{φ ψ b β:ℝ→ℝ}
    (P:HasDerivAt φ a v)(Q:HasDerivAt ψ α v)(B:HasDerivAt b c v)(D:HasDerivAt β γ v):
    HasDerivAt (fun t=>symV L r (φ t) (ψ t) (b t) (β t))
      (symVD L r (φ v) (ψ v) a α (b v) (β v) c γ) v:=by
  unfold symV symVD
  apply (((P.fun_mul D).fun_sub (Q.fun_mul B)).const_mul (weight L r)).congr_deriv
  ring
theorem actual_symR_jet {L m r c γ d δ:ℝ}{φ ψ a α b β:ℝ→ℝ}(rp:0<r)
    (P:HasDerivAt φ (b r) r)(Q:HasDerivAt ψ (β r) r)
    (A:HasDerivAt a c r)(C:HasDerivAt α γ r)
    (B:HasDerivAt b d r)(D:HasDerivAt β δ r):
    HasDerivAt (fun z=>symR L m z (φ z) (ψ z) (a z) (α z) (b z) (β z))
      (symRD L m r (φ r) (ψ r) (a r) (α r) (b r) (β r) c γ d δ) r:=by
  unfold symR symRD
  have E:=(P.fun_mul C).fun_sub (Q.fun_mul A)
  have F:=(P.fun_mul D).fun_sub (Q.fun_mul B)
  apply ((weight_jet L r).fun_mul (E.fun_add ((f_r L m rp).fun_mul F))).congr_deriv
  ring
theorem divergence_identity (L m r k M2 p q a α b β c γ d δ:ℝ):
    symVD L r p q a α b β c γ+symRD L m r p q a α b β c γ d δ=
      p*waveRow L m r k M2 q α β γ δ-q*waveRow L m r k M2 p a b c d:=by
  unfold symVD symRD waveRow spatialRow
  ring
theorem actual_symplectic_conservation {L k M2 v r c γ d δ:ℝ}(rp:0<r)(m:ℝ→ℝ)
    (φ ψ a α b β:ℝ→ℝ→ℝ)
    (P:HasDerivAt (fun t=>φ t r) (a v r) v)(Q:HasDerivAt (fun t=>ψ t r) (α v r) v)
    (Pr:HasDerivAt (φ v) (b v r) r)(Qr:HasDerivAt (ψ v) (β v r) r)
    (B:HasDerivAt (fun t=>b t r) c v)(D:HasDerivAt (fun t=>β t r) γ v)
    (A:HasDerivAt (a v) c r)(C:HasDerivAt (α v) γ r)
    (Br:HasDerivAt (b v) d r)(Dr:HasDerivAt (β v) δ r)
    (E1:rawEL L k M2 m φ a b v r=0)(E2:rawEL L k M2 m ψ α β v r=0):
    deriv (fun t=>symV L r (φ t r) (ψ t r) (b t r) (β t r)) v+
      deriv (fun u=>symR L (m v) u (φ v u) (ψ v u) (a v u) (α v u) (b v u) (β v u)) r=0:=by
  rw [(actual_symV_jet P Q B D).deriv,(actual_symR_jet rp Pr Qr A C Br Dr).deriv,divergence_identity L (m v) r k M2]
  rw [(physical_wave rp m φ a b B A Br).mp E1,(physical_wave rp m ψ α β D C Dr).mp E2]
  ring
theorem shell_current_match {L r:ℝ}{pP pM qP qM bP bM βP βM:ℝ}
    (p:pP=pM)(q:qP=qM)(b:bP=bM)(bp:βP=βM):
    symV L r pP qP bP βP=symV L r pM qM bM βM:=by rw [p,q,b,bp]
#print axioms original_symplectic
#print axioms actual_symplectic_conservation
#print axioms shell_current_match
end AdS5CFT4.Gauge.VaidyaKG
