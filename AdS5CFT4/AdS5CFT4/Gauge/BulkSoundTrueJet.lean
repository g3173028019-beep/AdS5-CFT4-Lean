import AdS5CFT4.Gauge.BulkSoundReverse

/-! # The radial Bianchi constraints differentiate on the actual metric
A C² radial lift satisfying the original constraints in a neighborhood
and the scalar equation at a regular noncharacteristic point obeys the
full 5d Einstein evolution there. The differentiated constraints are
derived here, not required of the physical solution as extra equations. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.Raw
open Complex Filter Set Ix
open scoped Topology
abbrev Vec:=Fin 4→ℂ
private theorem hc_der {u:ℝ} {H D:ℝ→Vec} {e:Vec} (w q:ℂ)
    (A:HasDerivAt H (D u) u) (B:HasDerivAt D e u) :
    HasDerivAt (fun r:ℝ=>hc w q r (pack (H r)) (pack (D r)))
      (hc1 w q u (pack (H u)) (pack (D u)) (pack e)) u := by
  have Hp:=hasDerivAt_pi.mp A;have Dp:=hasDerivAt_pi.mp B
  have U:HasDerivAt (fun r:ℝ=>(r:ℂ)) (1:ℂ) u:=(hasDerivAt_id' u).ofReal_comp
  have F:HasDerivAt (fun r:ℝ=>f r) (-2*(u:ℂ)) u:=by
    apply ((hasDerivAt_const u (1:ℂ)).sub (U.pow 2)).congr_deriv;ring
  apply (((((((((hasDerivAt_const u (3:ℂ)).mul U).mul (F.pow 2)).mul (Dp 0)).add (((U.mul ((U.pow 2).sub (hasDerivAt_const u (3:ℂ)))).mul F).mul ((Dp 2).add (Dp 3)))).add ((((hasDerivAt_const u (2 * q ^ 2:ℂ)).mul U).mul F).mul (Hp 0))).add ((((hasDerivAt_const u (4 * q:ℂ)).mul U).mul (hasDerivAt_const u (w:ℂ))).mul (Hp 1))).add ((((hasDerivAt_const u (2:ℂ)).mul U).mul (hasDerivAt_const u (w ^ 2:ℂ))).mul (Hp 2))).add ((((hasDerivAt_const u (2:ℂ)).mul U).mul ((hasDerivAt_const u (w ^ 2:ℂ)).sub ((hasDerivAt_const u (q ^ 2:ℂ)).mul F))).mul (Hp 3))).congr_deriv
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.pow_apply,hc1,pack];ring
private theorem tc_der {u:ℝ} {H D:ℝ→Vec} {e:Vec} (w q:ℂ)
    (A:HasDerivAt H (D u) u) (B:HasDerivAt D e u) :
    HasDerivAt (fun r:ℝ=>tc w q r (pack (H r)) (pack (D r)))
      (tc1 w q u (pack (H u)) (pack (D u)) (pack e)) u := by
  have Hp:=hasDerivAt_pi.mp A;have Dp:=hasDerivAt_pi.mp B
  have U:HasDerivAt (fun r:ℝ=>(r:ℂ)) (1:ℂ) u:=(hasDerivAt_id' u).ofReal_comp
  have F:HasDerivAt (fun r:ℝ=>f r) (-2*(u:ℂ)) u:=by
    apply ((hasDerivAt_const u (1:ℂ)).sub (U.pow 2)).congr_deriv;ring
  apply (((((F.mul (hasDerivAt_const u (q:ℂ))).mul (Dp 1)).add ((F.mul (hasDerivAt_const u (w:ℂ))).mul ((Dp 2).add (Dp 3)))).add (((hasDerivAt_const u (2 * q:ℂ)).mul U).mul (Hp 1))).add ((U.mul (hasDerivAt_const u (w:ℂ))).mul ((Hp 2).add (Hp 3)))).congr_deriv
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.pow_apply,tc1,pack];ring
private theorem zc_der {u:ℝ} {H D:ℝ→Vec} {e:Vec} (w q:ℂ)
    (A:HasDerivAt H (D u) u) (B:HasDerivAt D e u) :
    HasDerivAt (fun r:ℝ=>zc w q r (pack (H r)) (pack (D r)))
      (zc1 w q u (pack (H u)) (pack (D u)) (pack e)) u := by
  have Hp:=hasDerivAt_pi.mp A;have Dp:=hasDerivAt_pi.mp B
  have U:HasDerivAt (fun r:ℝ=>(r:ℂ)) (1:ℂ) u:=(hasDerivAt_id' u).ofReal_comp
  have F:HasDerivAt (fun r:ℝ=>f r) (-2*(u:ℂ)) u:=by
    apply ((hasDerivAt_const u (1:ℂ)).sub (U.pow 2)).congr_deriv;ring
  apply (((((F.mul (hasDerivAt_const u (q:ℂ))).mul (Dp 0)).add ((hasDerivAt_const u (w:ℂ)).mul (Dp 1))).sub ((F.mul (hasDerivAt_const u (q:ℂ))).mul (Dp 3))).sub (((hasDerivAt_const u (q:ℂ)).mul U).mul (Hp 0))).congr_deriv
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.pow_apply,zc1,pack];ring
theorem true_local_Einstein {u:ℝ} {w q:ℂ} (un:(u:ℂ)≠0) (fnz:f u≠0) (dn:3*w^2+q^2*((u:ℂ)^2-3)≠0)
    {H D:ℝ→Vec} {e:Vec} (A:HasDerivAt H (D u) u) (B:HasDerivAt D e u)
    (rows:∀ᶠ v:ℝ in 𝓝 u,Ec w q v (pack (H v)) (pack (D v))=0 ∧
      E0r w q v (pack (H v)) (pack (D v))=0 ∧ E1r w q v (pack (H v)) (pack (D v))=0)
    (m:master w q u (Z w q u (pack (H u))) (Z1 w q u (pack (H u)) (pack (D u)))
        (Z2 w q u (pack (H u)) (pack (D u)) (pack e))=0) :
    let s:=pack (H u);let v:=pack (D u);let a:=pack e
    ein w q u s v a t t=0 ∧ ein w q u s v a t z=0 ∧ ein w q u s v a z z=0 ∧
    ein w q u s v a x x=0 ∧ Euu w q u s v a=0 := by
  dsimp only;obtain ⟨r0,r1,r2⟩:=rows.self_of_nhds
  have F:Continuous (fun r:ℝ=>f r):=by unfold f;fun_prop
  have near : ∀ᶠ v:ℝ in 𝓝 u, hc w q v (pack (H v)) (pack (D v))=0 ∧
      tc w q v (pack (H v)) (pack (D v))=0 ∧ zc w q v (pack (H v)) (pack (D v))=0 := by
    filter_upwards [rows,F.continuousAt.eventually_ne fnz] with v e n
    obtain ⟨a,b,c⟩:=cleared_constraints n w q (pack (H v)) (pack (D v))
    simp [a,b,c,e.1,e.2.1,e.2.2]
  have zer {v:ℝ→ℂ} {k:ℂ} (D:HasDerivAt v k u) (E:v=ᶠ[𝓝 u] fun _=>0) : k=0 :=
    D.unique ((hasDerivAt_const u 0).congr_of_eventuallyEq E)
  exact original_evolution un fnz dn r0 r1 r2
    (zer (hc_der w q A B) (near.mono fun _ e=>e.1))
    (zer (tc_der w q A B) (near.mono fun _ e=>e.2.1))
    (zer (zc_der w q A B) (near.mono fun _ e=>e.2.2)) m
#print axioms true_local_Einstein
end AdS5CFT4.Gauge.BulkSound.Raw
