import ReinasRealiza
namespace ReinasUnion.Lineal
open Finset ReinasCoste ReinasExtraccion ReinasCorrespondencia ReinasRecorte
open ReinasEmpareja ReinasNexos ReinasComponentes ReinasDiscos ReinasInserta
open ReinasMetas.Exterior ReinasRefina ReinasRamas ReinasFibras.Insercion
open ReinasFisica ReinasMarca ReinasUnica ReinasUnica.Bloques
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 2700

variable {T : Tablero} {X : Campos T} {D : Diagrama}
variable {n s J p : ℕ} {U L R C : Finset ℕ} {B b K r : ℝ} {w : Finset ℕ → ℂ → ℂ}
    (Y : DatosRama n s J p b B K r U L R C w)

theorem ciclos (M : Motor s K) {g : ℕ} (hg : 2 ≤ g) : M.ciclos 1 g = 0 := by
  by_contra hn
  have := M.gradoC 1 g hn
  omega


theorem hayDiagonal (hv : D.Valido) (hq : D.q = 1) :
    ∃ F ∈ D.dirs 0, ¬ Extremos.eje F := by
  by_contra! he
  have hs : D.dirs 0 ⊆ ({Fam.R,Fam.C} : Finset Fam) := by
    intro F hF
    rw [mem_insert,mem_singleton]
    exact he F hF
  have hu := card_le_card hs
  have hc := v_card hv (i:=0) (by omega)
  have h₂ : ({Fam.R,Fam.C} : Finset Fam).card = 2 := by decide
  omega

/-- Una identidad en una diagonal obliga a que los demás puertos
del mismo nudo sean de campo. Sólo hay un sitio de esa familia. -/
theorem segundo (hv : D.Valido) (hq : D.q = 1) {k t : ℕ} {F : Fam}
    (hF : ¬ Extremos.eje F) (hk : k < D.m) (hf : D.fam k = F)
    (he : D.par (.sitio 0 F) = .nudo k t) :
    ∃ t', Puerto.nudo k t' ∈ D.Puertos ∧ D.tipo (.nudo k t') = .campo := by
  let r := if t = 0 then 1 else 0
  have hn : r ≠ t := by unfold r; split <;> omega
  have hu := v_puertos hv hk
  have hp := (nudo_mem D k r).mpr ⟨hk,by unfold r; split <;> omega⟩
  refine ⟨r,hp,?_⟩
  cases ht : D.tipo (.nudo k r) with
  | campo => rfl
  | identidad =>
    obtain ⟨hb,hi,_,_⟩ := v_par hv hp
    obtain ⟨hg,hno⟩ := v_ident hv hp ht
    cases ha : D.par (.nudo k r) with
    | marca =>
      rw [ha] at hb hg
      have he' : D.famP .marca = F := hg.trans hf
      exact (hF (he' ▸ Extremos.marcaEje hv hb)).elim
    | nudo => simp [ha,Puerto.esNudo] at hno
    | sitio j G =>
      rw [ha] at hb hi hg
      have hj := ((sitio_mem D j G).mp hb).1
      have hg' : G = D.fam k := hg
      rw [show j = 0 by omega,hg',hf,he] at hi
      exact (hn (Puerto.nudo.inj hi).2.symm).elim

theorem campoDiagonal (hv : D.Valido) (hq : D.q = 1) :
    ∃ a ∈ D.Puertos, D.tipo a = .campo ∧ ¬ Extremos.eje (D.famP a) := by
  obtain ⟨F,hF,hn⟩ := hayDiagonal hv hq
  have hp := (sitio_mem D 0 F).mpr ⟨by omega,hF⟩
  cases ht : D.tipo (.sitio 0 F) with
  | campo => exact ⟨_,hp,ht,hn⟩
  | identidad =>
    obtain ⟨hb,_,hne,_⟩ := v_par hv hp
    have hg := (v_ident hv hp ht).1
    cases he : D.par (.sitio 0 F) with
    | marca =>
      rw [he] at hb hg
      have he' : D.famP .marca = F := hg
      exact (hn (he' ▸ Extremos.marcaEje hv hb)).elim
    | sitio j G =>
      rw [he] at hb hg
      have hj := ((sitio_mem D j G).mp hb).1
      have hg' : G = F := hg
      exact (hne (by rw [he,hg',show j = 0 by omega])).elim
    | nudo k t =>
      rw [he] at hb hg
      have hk := ((nudo_mem D k t).mp hb).1
      have hf : D.fam k = F := hg
      obtain ⟨t',hp',ht'⟩ := segundo hv hq hn hk hf he
      exact ⟨_,hp',ht',by simpa only [Diagrama.famP,hf] using hn⟩

theorem enlace (hv : D.Valido) (hq : D.q = 1) :
    ∃ p ∈ enlaces D, ¬ Extremos.eje (D.famP p) ∨ ¬ Extremos.eje (D.famP (D.par p)) := by
  obtain ⟨p,hp,ht,hn⟩ := campoDiagonal hv hq
  obtain ⟨hp',hpp,hne,htt⟩ := v_par hv hp
  by_cases h : p.orden < (D.par p).orden
  · exact ⟨p, mem_filter.mpr ⟨hp,ht,h⟩,.inl hn⟩
  · have ho : (D.par p).orden < (D.par (D.par p)).orden := by
      rw [hpp]
      have := show p.orden ≠ (D.par p).orden from fun e => hne (orden_inj e).symm
      omega
    exact ⟨_,mem_filter.mpr ⟨hp',htt.trans ht,ho⟩,.inr (by rw [hpp]; exact hn)⟩

include Y in
theorem bloquea {x : Linea} (h : ¬ Extremos.eje x.1) : x ∉ soporte n R ∧ x ∉ soporte n C := by
  have hx : x ∉ soporte n (ejesF n L) := by
    intro h'
    have hi : x ∈ soporte n L := ReinasMetas.Exterior.restringe n
      (show ejesF n L ⊆ L from fun _ h => (enFilas.mp h).1) h'
    exact h (Or.inl ((Extremos.filaSoporte hi).mp h'))
  have hy : x ∉ soporte n (ejesC n L) := by
    intro h'
    have hi : x ∈ soporte n L := ReinasMetas.Exterior.restringe n
      (show ejesC n L ⊆ L from fun _ h => (enColumnas.mp h).1) h'
    exact h (Or.inr ((Extremos.columnaSoporte hi).mp h'))
  rcases Ordinarios.ejes Y with ⟨hR,hC⟩|⟨hC,hR⟩
  · rw [hR,hC]; exact ⟨hx,hy⟩
  · rw [hR,hC]; exact ⟨hy,hx⟩

include Y in
theorem cero (x y : Linea) (h : ¬Extremos.eje x.1 ∨ ¬Extremos.eje y.1) :
    dTorres (soporte n R) (soporte n C) (s:ℝ) x y = 0 := by
  rcases h with h|h
  · obtain ⟨hx,hy⟩ := bloquea Y (x:=x) h
    simp [dTorres,hx,hy]
  · obtain ⟨hx,hy⟩ := bloquea Y (x:=y) h
    simp [dTorres,filaT,hx,hy]

def Axial (E : Etiquetas X) : Prop :=
  ∀ x y : Linea, (¬Extremos.eje x.1 ∨ ¬Extremos.eje y.1) →
  ∀ a, longitud (E.campo x y a) = 0 → (X.campo x y).peso a = 0

theorem camino (S A B : Finset Linea) (t : ℝ) {H : MatPaq}
    (δ : GradosH H) (N : ℕ) (x y : Linea) (h : dTorres A B t x y = 0) :
    ∀ a, longitud (leeArista S (eTorres A B t) (tramosTorres A B t) δ N x y a) = 0 →
      (arista S (eTorres A B t) (pTorres A B t) H N x y).peso a = 0 := by
  intro a ha
  rw [longitudArista] at ha
  obtain ⟨l,a⟩ := a
  change l = 0 at ha
  subst l
  change ((dTorres A B t x y : ℝ) : ℂ) = 0
  simp [h]

theorem fisica : Axial (Balance.motor Y).etiquetas := by
  intro x y h
  let H := hPaq (2*r) (ordenInsercion J n) (fibrasFila (catalogo n U) L)
    (columnasGram (columna n) (viva L Y.x))
  exact camino (soporte n L) (soporte n R) (soporte n C) (s:ℝ)
    (show GradosH H from fun _ _ q => q.1) (ordenInsercion J n) x y (cero Y x y h)

theorem par {E : Etiquetas X} (h : Axial E) (e : ℝ) (x y : Linea) (t : Tipo) (a b : Bool)
    (ht : t = .campo) (he : ¬Extremos.eje x.1 ∨ ¬Extremos.eje y.1) :
    ∀ w, longitud (codigoParZ E e x y t a b w) = 0 →
      (paqueteParZ (X:=X) e x y t a b).peso w = 0 := by
  subst t
  cases a <;> cases b
  · exact h _ _ he
  · intro w hw
    exact mul_eq_zero_of_right _ (h x y he w hw)
  · intro w hw
    have hv : longitud (invierte (E.campo y x w)) = 0 := hw
    rw [(invierteExtremos _).1] at hv
    exact mul_eq_zero_of_right _ (h y x he.symm w hv)
  · exact h _ _ he

theorem red {E : Etiquetas X} (h : Axial E) (hv : D.Valido) (hq : D.q ≠ 0)
    (i : (redAbierta X D).indice) (ha : gradoSitios (fichasRed E D i) = 1) :
    (redAbierta X D).peso i = 0 := by
  have hle := (puenteGrados (fichasRed E D i)).1
  obtain ⟨p,hp,he⟩ := enlace hv (by omega)
  have hz : longitudTotal (fichasRed E D i) = 0 := by omega
  have hl := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
    (show (∑ p ∈ enlaces D, longitud ((fichasRed E D i).cadena p)) = 0 from hz) p hp
  obtain ⟨pos,lam,mu,b,a⟩ := i
  have hp' : p ∈ D.primeros := mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.2⟩
  have hh : ∀ x, longitud (leePuerto E D pos lam mu p x) = 0 →
      (parAbierto X D pos lam mu p).peso x = 0 :=
    par h (D.entrada T pos lam mu p) (D.lineaP T pos lam mu p)
      (D.lineaP T pos lam mu (D.par p)) (D.tipo p) p.esNudo (D.par p).esNudo
      (mem_filter.mp hp).2.1 (by simpa only [ReinasPuente.Fondo.lineaPrimera] using he)
  have hc : (fichasRed E D ⟨pos,lam,mu,b,a⟩).cadena p =
      leePuerto E D pos lam mu p (a ⟨p,hp'⟩) := by
    change (if h : p ∈ D.primeros then leePuerto E D pos lam mu p (a ⟨p,h⟩)
      else elemental) = _
    rw [dif_pos hp']
  rw [hc] at hl
  have hz' : (∏ q : D.primeros, (parAbierto X D pos lam mu q).peso (a q)) = 0 :=
    prod_eq_zero (mem_univ (⟨p,hp'⟩ : D.primeros)) (hh _ hl)
  simp only [redAbierta,escalaPaq,unePaq,terminoAbierto,cruzaPaq,prodPaq,hz',mul_zero]

theorem reduce {E : Etiquetas X} (h : Axial E) (S : Finset Diagrama)
    (hS : ∀ d ∈ S, d.Valido) (g : ℕ) :
    redes X (grados (fichasRed E)) S 1 g =
      redes X (grados (fichasRed E)) (S.filter fun d => d.q = 0) 1 g := by
  unfold redes
  symm
  apply sum_subset (filter_subset _ _)
  intro d hd hn
  have hq : d.q ≠ 0 := fun h => hn (mem_filter.mpr ⟨hd,h⟩)
  unfold porGrados
  refine sum_eq_zero fun i hi => ?_
  have he : (gradoSitios (fichasRed E d i),gradoAuxiliar (fichasRed E d i)) =
    (1,g) := (mem_filter.mp hi).2
  exact red h (hS d hd) hq i (Prod.mk.inj he).1

theorem ordinaria {g : ℕ} (hg : 2 ≤ g) (l : ℕ) :
    let M := Balance.motor Y
    lee (serieU M l) 1 g =
      (s:ℂ)^g * ∑ j ∈ range (l+1), redes M.X (grados (fichasRed M.etiquetas))
        ((sumasFinitas j M.T).1.choose.filter fun d => d.q = 0) 1 g := by
  dsimp only
  simp only [serieU,leeDilata,ReinasUnica.tot,leeFin,leeDos,ordenes,sinMarca,ciclos _ hg,ite_self,add_zero]
  congr 1
  refine sum_congr rfl fun j _ => reduce (fisica Y) _ ?_ _
  exact fun d hd => (((sumasFinitas j (Balance.motor Y).T).1.choose_spec.1 d).mp hd).1

theorem marcada (g l : ℕ) :
    let M := Balance.motor Y
    lee (serieV M l) 1 g =
      (s:ℂ)^g * ∑ j ∈ range l, redes M.X (grados (fichasRed M.etiquetas))
        ((sumasFinitas (j+1) M.T).2.choose.filter fun d => d.q = 0) 1 g := by
  dsimp only
  simp only [serieV,leeDilata,ReinasUnica.pos,leeFin,leeDos,ordenes,conMarca]
  congr 1
  refine sum_congr rfl fun j _ => reduce (fisica Y) _ ?_ _
  exact fun d hd => (((sumasFinitas (j+1) (Balance.motor Y).T).2.choose_spec.1 d).mp hd).1

end
end ReinasUnion.Lineal

