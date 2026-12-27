import ReinasTercero.FormaBase

/-! # `LeyForma`, 2: cuántos grupos hay

Con coste uno, la cota de rango y el cobro de extremos dejan un presupuesto de 20 (en veinteavos) para la suma
de las ganancias de los grupos y 10 por cada nudo libre o marca (`fo_cuenta`). Un grupo tiene a lo sumo p - 1
direcciones con vecina, gana al menos 10 si son dos o menos y al menos 5 siempre, con igualdad sólo en los
sitios solos con tres. Luego hay uno, dos o cuatro grupos. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasCoste.Diagrama
noncomputable section

variable {D : Diagrama}

/-! ## Ganancia de un grupo -/

theorem fo_ganaDiez {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ 2) : 10 ≤ ReinasPF.ganancia20 a b := by
  unfold ReinasPF.ganancia20 ReinasPF.salidas
  split_ifs with h h0
  · subst h; interval_cases b <;> simp [ReinasPF.mu20]
  · subst h0; simp only [ReinasPF.mu20]; omega
  · have : 10 ≤ ReinasPF.mu20 b := by interval_cases b <;> simp_all [ReinasPF.mu20]
    omega

theorem fo_ganaCinco {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ 4) : 5 ≤ ReinasPF.ganancia20 a b := by
  have := ReinasPF.g2.1 a b ha hb
  omega

theorem fo_ganaJusto {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ 4) (h : ReinasPF.ganancia20 a b ≤ 5) : a = 1 ∧ b = 3 := by
  have h1 := ReinasPF.g2.1 a b ha hb
  have ha1 : a = 1 := by omega
  subst ha1
  refine ⟨rfl,?_⟩
  revert h
  unfold ReinasPF.ganancia20 ReinasPF.salidas
  interval_cases b <;> simp [ReinasPF.mu20]

/-! ## Presupuesto -/

/-- Un grupo tiene a lo sumo una dirección con vecina por cada uno de los demás grupos. -/
theorem fo_direcciones {g : Finset (Fin D.q)} (hg : g ∈ D.grupos) : D.b g + 1 ≤ D.p := by
  classical
  obtain ⟨r0,-,rfl⟩ := mem_image.mp hg
  set r := rep D r0 with hr
  have hrr : rep D r = r := rep_rep D r0
  have hcl : D.clase r0 = D.clase r := clase_eq (rep_mismo D r0)
  rw [hcl,rg_b,p_eq]
  have hm : r ∈ univ.filter fun i => rep D i = i := mem_filter.mpr ⟨mem_univ _,hrr⟩
  have := card_le_card_of_injOn (s := rg_H D r) (t := (univ.filter fun i => rep D i = i).erase r) (rg_vec D r)
    (fun F hF => mem_erase.mpr ⟨rg_vec_ne (rg_mem_H.mp hF),
      mem_filter.mpr ⟨mem_univ _,rg_vec_rep (rg_mem_H.mp hF)⟩⟩)
    (fun F hF F' hF' h => rg_vec_iny (rg_mem_H.mp hF) (rg_mem_H.mp hF') h)
  rw [card_erase_of_mem hm] at this
  have : 0 < (univ.filter fun i => rep D i = i).card := card_pos.mpr ⟨r,hm⟩
  omega

theorem fo_grupoCard {g : Finset (Fin D.q)} (hg : g ∈ D.grupos) : 1 ≤ g.card := by
  obtain ⟨r,-,rfl⟩ := mem_image.mp hg
  exact card_pos.mpr (clase_ne D r)

/-- El presupuesto con coste uno, por veinte. -/
theorem fo_cuenta (hv : D.Valido) (hc : D.Conexo) (h1 : D.coste = 1)
    (hex : ¬ (D.p = 1 ∧ D.k = 0 ∧ D.marca = none)) :
    ∑ g ∈ D.grupos, ReinasPF.ganancia20 g.card (D.b g) + 10 * ((D.f:ℤ) + (D.xb + D.xd)) ≤ 20 := by
  have hR := ReinasCoste.rango D hv hc
  have hE := cobro D hv hc hex
  have hq : ∑ g ∈ D.grupos, ((g.card:ℕ):ℤ) = (D.q:ℤ) := by exact_mod_cast suma_grupos D
  have hs : ∑ g ∈ D.grupos, ReinasPF.ganancia20 g.card (D.b g) = 20*(D.q:ℤ) - 40*D.p +
      ∑ g ∈ D.grupos, ReinasPF.mu20 (D.b g) + 10*∑ g ∈ D.grupos, ReinasPF.salidas g.card (D.b g) := by
    have hp : ∑ _g ∈ D.grupos, (40:ℤ) = 40*D.p := by
      rw [sum_const,nsmul_eq_mul]; change (D.p:ℤ)*40 = _; ring
    rw [← hq,← hp,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    unfold ReinasPF.ganancia20
    ring
  unfold coste at h1
  rw [hs]
  linarith

theorem fo_marca (D : Diagrama) : (D.xb:ℤ) + D.xd = 0 ↔ D.marca = none := by
  rw [xb_xd]
  cases D.marca <;> simp

/-! ## Los tres casos -/

/-- Con tres grupos o menos cada uno gana al menos 10. -/
theorem fo_diez (hp : D.p ≤ 3) : (D.p:ℤ)*10 ≤ ∑ g ∈ D.grupos, ReinasPF.ganancia20 g.card (D.b g) := by
  have := card_nsmul_le_sum D.grupos (fun g => ReinasPF.ganancia20 g.card (D.b g)) 10 fun g hg =>
    fo_ganaDiez (fo_grupoCard hg) (by have := fo_direcciones hg; omega)
  rwa [nsmul_eq_mul] at this

/-- Hay uno, dos o cuatro grupos. -/
theorem fo_numero (hv : D.Valido) (hc : D.Conexo) (h1 : D.coste = 1) (hq : 0 < D.q) :
    D.p = 1 ∨ D.p = 2 ∨ D.p = 4 := by
  have hp0 : 0 < D.p := card_pos.mpr ⟨D.clase ⟨0,hq⟩,mem_image_of_mem _ (mem_univ _)⟩
  by_contra hno
  have hs := fo_cuenta hv hc h1 (by omega)
  have hcinco : (D.p:ℤ)*5 ≤ ∑ g ∈ D.grupos, ReinasPF.ganancia20 g.card (D.b g) := by
    have := card_nsmul_le_sum D.grupos (fun g => ReinasPF.ganancia20 g.card (D.b g)) 5 fun g hg =>
      fo_ganaCinco (fo_grupoCard hg) (b_le D g)
    rwa [nsmul_eq_mul] at this
  have hp3 : D.p = 3 := by omega
  have hdiez := fo_diez (D := D) (by omega)
  omega

/-- Con un grupo, nudos libres y marca suman uno a lo sumo. -/
theorem fo_uno (hv : D.Valido) (hc : D.Conexo) (h1 : D.coste = 1) (hp : D.p = 1) :
    D.f + (if D.marca.isSome then 1 else 0) ≤ 1 := by
  by_cases hex : D.p = 1 ∧ D.k = 0 ∧ D.marca = none
  · rw [(grupoCerrado D hv hc hex.1 hex.2.1 hex.2.2).1,hex.2.2]; simp
  · have hs := fo_cuenta hv hc h1 hex
    have hd := fo_diez (D := D) (by omega)
    rw [xb_xd,hp] at *
    split_ifs at hs ⊢ <;> omega

/-- Con dos grupos no hay nudos libres ni marca. -/
theorem fo_dos (hv : D.Valido) (hc : D.Conexo) (h1 : D.coste = 1) (hp : D.p = 2) :
    D.f = 0 ∧ D.marca = none := by
  have hs := fo_cuenta hv hc h1 (by omega)
  have hd := fo_diez (D := D) (by omega)
  rw [hp] at hd
  refine ⟨by omega,(fo_marca D).mp (by omega)⟩

/-- Con cuatro grupos, son cuatro sitios solos con tres direcciones, sin nudos libres, marca ni enlaces. -/
theorem fo_cuatro (hv : D.Valido) (hc : D.Conexo) (h1 : D.coste = 1) (hp : D.p = 4) :
    D.f = 0 ∧ D.marca = none ∧ D.k = 0 ∧ D.q = 4 ∧ ∀ g ∈ D.grupos, g.card = 1 ∧ D.b g = 3 := by
  classical
  have hs := fo_cuenta hv hc h1 (by omega)
  have hgr : D.grupos.card = 4 := hp
  have hc5 : ∀ g ∈ D.grupos, 5 ≤ ReinasPF.ganancia20 g.card (D.b g) := fun g hg =>
    fo_ganaCinco (fo_grupoCard hg) (b_le D g)
  have hsum := card_nsmul_le_sum D.grupos (fun g => ReinasPF.ganancia20 g.card (D.b g)) 5 hc5
  rw [hgr,nsmul_eq_mul] at hsum
  have htodo : ∀ g ∈ D.grupos, g.card = 1 ∧ D.b g = 3 := by
    intro g hg
    refine fo_ganaJusto (fo_grupoCard hg) (b_le D g) ?_
    have hr := card_nsmul_le_sum (D.grupos.erase g) (fun g => ReinasPF.ganancia20 g.card (D.b g)) 5
      fun g' hg' => hc5 g' (mem_of_mem_erase hg')
    rw [card_erase_of_mem hg,hgr,nsmul_eq_mul] at hr
    have := add_sum_erase D.grupos (fun g => ReinasPF.ganancia20 g.card (D.b g)) hg
    push_cast at hr hsum
    simp only at this
    omega
  have hq : D.q = 4 := by
    rw [← suma_grupos D,sum_congr rfl fun g hg => (htodo g hg).1,sum_const,hgr]; rfl
  have hx : D.f = 0 ∧ (D.xb:ℤ) + D.xd = 0 := by push_cast at hsum; constructor <;> omega
  refine ⟨hx.1,(fo_marca D).mp hx.2,?_,hq,htodo⟩
  have hR := ReinasCoste.rango D hv hc
  rw [sum_congr rfl fun g hg => by rw [(htodo g hg).2],sum_const,hgr,hq,hp] at hR
  unfold coste at h1
  rw [hx.1,hq] at h1
  simp only [ReinasPF.mu20,nsmul_eq_mul] at hR
  push_cast at hR h1
  omega

end
end ReinasTercero
