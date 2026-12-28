import AdS5CFT4.Moduli.RGStripCGeometry
/-! Genuine inverse-warp radial factor for a monotone wall.
Assume the physical regular inverse coordinate exists, rather
than supplying an arbitrary positive monotone function as NEC. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.StripC
open Real Filter Set
open scoped Topology

theorem inverse_factor {A D R P:ℝ→ℝ}
    (ha:∀u,HasDerivAt A (D u) u)(hr:∀a,HasDerivAt R (P a) a)
    (hInv:∀a,A (R a)=a)(dp:∀u,0<D u)(a:ℝ):
    P a=(D (R a))⁻¹:=by
  have J:HasDerivAt (fun a=>A (R a)) (D (R a)*P a) a:=(ha (R a)).comp a (hr a)
  have E:(fun a=>A (R a))=fun a:ℝ=>a:=funext hInv
  rw [E] at J
  have C:=J.unique (hasDerivAt_id a)
  field_simp [(dp _).ne']
  nlinarith [C]

theorem inverse_metric_NEC {A D DD R P:ℝ→ℝ}
    (ha:∀u,HasDerivAt A (D u) u)(hd:∀u,HasDerivAt D (DD u) u)
    (hr:∀a,HasDerivAt R (P a) a)(hInv:∀a,A (R a)=a)
    (dp:∀u,0<D u)
    (nec:∀u v,form (metric (A u)) v=0→0≤form (ricci A u) v):
    Monotone P ∧ ∀a,0<P a:=by
  have DN:∀u,DD u≤0:=fun u=>(actual_NEC (Eventually.of_forall ha) (ha u) (hd u)).mp (nec u)
  have DM:Antitone D:=antitone_of_deriv_nonpos (fun u=>(hd u).differentiableAt) fun u=>by
    rw [(hd u).deriv];exact DN u
  have AM:StrictMono A:=strictMono_of_deriv_pos fun u=>by rw [(ha u).deriv];exact dp u
  have RM:Monotone R:=by
    intro a b ab
    by_contra! h
    have J:=AM h
    rw [hInv,hInv] at J
    linarith
  constructor
  · intro a b ab
    simp_rw [inverse_factor ha hr hInv dp]
    exact inv_anti₀ (dp _) (DM (RM ab))
  · intro a;rw [inverse_factor ha hr hInv dp];exact inv_pos.mpr (dp _)

theorem inverse_metric_UV_bound {A D DD R P:ℝ→ℝ}{L:ℝ}(lp:0<L)
    (ha:∀u,HasDerivAt A (D u) u)(hd:∀u,HasDerivAt D (DD u) u)
    (hr:∀a,HasDerivAt R (P a) a)(hInv:∀a,A (R a)=a)
    (dp:∀u,0<D u)
    (nec:∀u v,form (metric (A u)) v=0→0≤form (ricci A u) v)
    (lim:Tendsto D atTop (𝓝 L⁻¹))(a:ℝ):P a≤L:=by
  have DN:∀u,DD u≤0:=fun u=>(actual_NEC (Eventually.of_forall ha) (ha u) (hd u)).mp (nec u)
  have DM:Antitone D:=antitone_of_deriv_nonpos (fun u=>(hd u).differentiableAt) fun u=>by
    rw [(hd u).deriv];exact DN u
  have H:L⁻¹≤D (R a):=le_of_tendsto lim ((eventually_ge_atTop (R a)).mono fun u hu=>DM hu)
  rw [inverse_factor ha hr hInv dp,←inv_inv L]
  exact inv_anti₀ (inv_pos.mpr lp) H

#print axioms inverse_factor
#print axioms inverse_metric_NEC
#print axioms inverse_metric_UV_bound
end AdS5CFT4.Moduli.RGWall.StripC
