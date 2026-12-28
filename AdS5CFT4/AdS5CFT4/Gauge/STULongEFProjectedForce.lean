import AdS5CFT4.Gauge.STULongEFForce
/-! True breathing and projected Cartan force first variations
for all three physical charges on the regular EF chart. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Finset Filter
open scoped BigOperators Topology
def efUForce(L B x dB dx:ℝ):ℝ:=U L B x*(-4*dB-dx)
def efQForce(R q B x dB dx:ℝ)(h:Mat)(v:V):ℝ:=
  Y B x*invZ R*(2*q*v 2+q^2*(-4*dB+2*dx-invZ R*h 2 2))
theorem actual_EF_Q_jet{R c:ℝ}(hr:0<R)(hc:0<c)(f q B x dB dx:ℝ)(h:Mat)(v:V)(I:ℝ→Mat)(ID:Mat)
    (I0:∀i j,I 0 i j=efInv R c f i j)
    (IJ:∀i j,HasDerivAt (fun ε=>I ε i j) (ID i j) 0)
    (inv:∀i j,(fun ε:ℝ=>∑k:N,efGpath R c f h ε i k*I ε k j)=ᶠ[𝓝 0](fun _=>δ i j)):
    HasDerivAt (fun ε=>Y (B+ε*dB) (x+ε*dx)*normEF I q v ε)
      (efQForce R q B x dB dx h v) 0:=by
  apply ((Yvar B x dB dx).mul (actual_EF_norm_jet hr hc f q h v I ID I0 IJ inv)).congr_deriv
  rw [normEF_zero R c f q v I I0]
  simp [efQForce] <;>ring
theorem actual_EF_all_forces{R c:ℝ}(hr:0<R)(hc:0<c)(f L B dB:ℝ)(q x dx:N→ℝ)(h:Mat)(v:N→V)
    (I:ℝ→Mat)(ID:Mat)(I0:∀i j,I 0 i j=efInv R c f i j)
    (IJ:∀i j,HasDerivAt (fun ε=>I ε i j) (ID i j) 0)
    (inv:∀i j,(fun ε:ℝ=>∑k:N,efGpath R c f h ε i k*I ε k j)=ᶠ[𝓝 0](fun _=>δ i j)):
    let A:=fun i ε=>U L (B+ε*dB) (x i+ε*dx i)
    let C:=fun i ε=>Y (B+ε*dB) (x i+ε*dx i)*normEF I (q i) (v i) ε
    let a:=fun i=>efUForce L B (x i) dB (dx i)
    let d:=fun i=>efQForce R (q i) B (x i) dB (dx i) h (v i)
    HasDerivAt (fun ε=>∑i:N,(A i ε/3-C i ε/6)) (∑i:N,(a i/3-d i/6)) 0 ∧
    ∀i:N,HasDerivAt (fun ε=>A i ε+C i ε-(∑j:N,(A j ε+C j ε))/3)
      (a i+d i-(∑j:N,(a j+d j))/3) 0:=by
  dsimp only
  have UX (i:N):HasDerivAt (fun ε=>U L (B+ε*dB) (x i+ε*dx i)) (efUForce L B (x i) dB (dx i)) 0:=
    Uvar L B (x i) dB (dx i)
  have QX (i:N):=actual_EF_Q_jet hr hc f (q i) B (x i) dB (dx i) h (v i) I ID I0 IJ inv
  refine ⟨HasDerivAt.fun_sum (fun i _=>((UX i).div_const 3).sub ((QX i).div_const 6)),?_⟩
  intro i
  exact ((UX i).add (QX i)).sub ((HasDerivAt.fun_sum (u:=Finset.univ) (fun j _=>(UX j).add (QX j))).div_const 3)
#print axioms actual_EF_all_forces
end AdS5CFT4.Gauge.STULongDual
