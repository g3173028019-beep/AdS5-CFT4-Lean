import AdS5CFT4.Localization.SusyRenyiWilsonUplift
/-! A genuine infinitesimal internal normal tilt of the selected
10d Wilson surface. In the supplied uplift (1409.0542 Eq.3.7),
the internal polar kinetic term is L² X_s √Δ dξ², and the
S³ fiber term is cos²ξ L²/(4√Δ X_s) times its pulled Gram.
Allow arbitrary values a and first derivatives p of the normal
perturbation, and arbitrary real entries B of the fiber Gram
(the signed Euclidean gauge term is permitted). At ξ=π/2
both internal terms have vanishing first variation, including
the true varying warp factor. This is pointwise stationarity in
that normal direction, not a global minimality proof. -/
noncomputable section
open Real Matrix
namespace AdS5CFT4.Localization.SusyRenyiWilson
open SusyRenyiHyperbolic SusyRenyiBolt
def angle(a e:ℝ):ℝ:=π/2+e*a
lemma angle_jet(a:ℝ):HasDerivAt (angle a) a 0:=by
  convert ((hasDerivAt_id (0:ℝ)).mul_const a).const_add (π/2) using 1 <;> first | rfl | simp
lemma sin_jet(a:ℝ):HasDerivAt (fun e↦sin (angle a e)) 0 0:=by
  convert (hasDerivAt_sin (angle a 0)).comp 0 (angle_jet a) using 1 <;> first | rfl | simp [angle]
lemma cos_sq_jet(a:ℝ):HasDerivAt (fun e↦cos (angle a e)^2) 0 0:=by
  have J:HasDerivAt (fun e↦cos (angle a e)) (-a) 0:=by
    convert (hasDerivAt_cos (angle a 0)).comp 0 (angle_jet a) using 1 <;> first | rfl | simp [angle]
  convert J.pow 2 using 1 <;> first | rfl | simp [angle]
lemma delta_jet(L q r a:ℝ):HasDerivAt (fun e↦Delta L q r (angle a e)) 0 0:=by
  convert (((sin_jet a).pow 2).const_mul ((Xs L q r)^(-2:ℤ))).add
    ((cos_sq_jet a).const_mul (Xs L q r)) using 1 <;> first | rfl | simp

lemma delta_0(L q r a:ℝ):Delta L q r (angle a 0)=(A L q r)^2:=by
  have E:A L q r≠0:=(A_pos L q r).ne'
  simp [angle,Delta,Xs,_root_.zpow_neg,inv_pow]
lemma warp_jet(L q r a:ℝ):HasDerivAt (fun e↦sqrt (Delta L q r (angle a e))) 0 0:=by
  have P:Delta L q r (angle a 0)≠0:=by rw [delta_0];exact pow_ne_zero _ (A_pos L q r).ne'
  convert (delta_jet L q r a).sqrt P using 1
  simp

def perturbedMetric(L q r a:ℝ)(p:Fin 2→ℝ)(B:Matrix (Fin 2) (Fin 2) ℝ)(e:ℝ):
    Matrix (Fin 2) (Fin 2) ℝ:=
  Matrix.of (fun i j↦
    sqrt (Delta L q r (angle a e)) * metric5 L q r i j+
    (L^2*Xs L q r*sqrt (Delta L q r (angle a e))*e^2) * (p i*p j)+
    (L^2/(4*sqrt (Delta L q r (angle a e))*Xs L q r)*cos (angle a e)^2) * B i j)
lemma metric_zero(L q r a:ℝ)(p:Fin 2→ℝ)(B:Matrix (Fin 2) (Fin 2) ℝ):
    perturbedMetric L q r a p B 0=metric10 L q r (π/2):=by
  ext i j
  simp [perturbedMetric,angle,metric10,smul_eq_mul]
lemma entry_jet(L q r a:ℝ)(p:Fin 2→ℝ)(B:Matrix (Fin 2) (Fin 2) ℝ)(i j:Fin 2):
    HasDerivAt (fun e↦perturbedMetric L q r a p B e i j) 0 0:=by
  have W:=warp_jet L q r a
  have W0:sqrt (Delta L q r (angle a 0))=A L q r:=by simp [angle,pole_warp]
  have X0:Xs L q r≠0:=by unfold Xs;positivity [A_pos L q r]
  have Q:4*sqrt (Delta L q r (angle a 0))*Xs L q r≠0:=by
    rw [W0];positivity [A_pos L q r]
  have E:HasDerivAt (fun e:ℝ↦e^2) 0 0 := by simpa using (hasDerivAt_pow 2 (0:ℝ))
  have V:HasDerivAt (fun e↦L^2/(4*sqrt (Delta L q r (angle a e))*Xs L q r)) 0 0:=by
    convert (hasDerivAt_const (0:ℝ) (L^2)).div ((W.const_mul 4).mul_const _) Q using 1
    simp
  have T:=((W.mul_const (metric5 L q r i j)).add ((((W.const_mul (L^2*Xs L q r)).mul E).mul_const (p i*p j)))).add
    ((V.mul (cos_sq_jet a)).mul_const (B i j))
  convert T using 1
  · ext e
    rfl
  · simp
theorem density_jet{L q r:ℝ}(L0:0<L)(Q:0<q)(R:rh L w q<r)
    (a:ℝ)(p:Fin 2→ℝ)(B:Matrix (Fin 2) (Fin 2) ℝ):
    HasDerivAt (fun e↦sqrt (perturbedMetric L q r a p B e).det) 0 0:=by
  have V:=entry_jet L q r a p B
  have D:HasDerivAt (fun e↦(perturbedMetric L q r a p B e).det) 0 0:=by
    convert ((V 0 0).mul (V 1 1)).sub ((V 0 1).mul (V 1 0)) using 1
    · ext e
      rw [det_fin_two]
      rfl
    · simp
  have N:(perturbedMetric L q r a p B 0).det≠0:=by
    rw [metric_zero,det10 L0 Q R];norm_num
  convert D.sqrt N using 1
  simp
#print axioms density_jet
end AdS5CFT4.Localization.SusyRenyiWilson
