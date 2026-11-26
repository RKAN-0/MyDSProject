from collections import deque
import heapq
import time
import tkinter as tk
from tkinter import messagebox, simpledialog


# ============================================================
# 01 · HIERARCHY: Tree & Recursion (Preorder & Subtree Size)
# ============================================================
class FSNode:
    def __init__(self, name, is_folder=True, size=0, parent=None):
        self.name = name
        self.is_folder = is_folder
        self.size = 0 if is_folder else size
        self.parent = parent
        self.children = {} if is_folder else None

    def get_path(self):
        parts = []
        cur = self
        while cur:
            parts.append(cur.name)
            cur = cur.parent
        parts.reverse()
        return "/" if len(parts) == 1 else "/" + "/".join(parts[1:])


# ============================================================
# 02 · ORDERING: Stack (LIFO Undo) & Queue (FIFO Tasks)
# ============================================================
class UndoStack:
    def __init__(self):
        self.items = []

    def push(self, action):
        self.items.append(action)

    def pop(self):
        return self.items.pop() if self.items else None


class TaskQueue:
    def __init__(self):
        self.items = deque()

    def enqueue(self, task):
        self.items.append(task)

    def dequeue(self):
        return self.items.popleft() if self.items else None


# ============================================================
# 03 · STORAGE: Linked List (Logs) & Min-Heap (Priority/Smallest)
# ============================================================
class LogNode:
    def __init__(self, record):
        self.record = record
        self.next = None


class OperationLinkedList:
    def __init__(self):
        self.head = None

    def append(self, record):
        new_node = LogNode(record)
        if not self.head:
            self.head = new_node
            return
        cur = self.head
        while cur.next:
            cur = cur.next
        cur.next = new_node

    def to_list(self):
        out = []
        cur = self.head
        while cur:
            out.append(cur.record)
            cur = cur.next
        return out


class MinHeapStorage:
    def __init__(self):
        self.heap = []

    def push(self, priority, item):
        heapq.heappush(self.heap, (priority, item))

    def pop(self):
        return heapq.heappop(self.heap) if self.heap else None

    @staticmethod
    def smallest_files(files, k=3):
        return heapq.nsmallest(k, files, key=lambda f: f.size)


# ============================================================
# 04 · PATH DICTIONARY & LINK GRAPH (Hash Table, BFS & DFS)
# ============================================================
class PathDictionary:
    def __init__(self, size=32):
        self.size = size
        self.buckets = [[] for _ in range(size)]
        self.paths = {}

    def _hash(self, key):
        return sum(ord(c) for c in key) % self.size

    def put(self, path, node):
        idx = self._hash(path)
        for pair in self.buckets[idx]:
            if pair[0] == path:
                pair[1] = node
                self.paths[path] = node
                return
        self.buckets[idx].append([path, node])
        self.paths[path] = node

    def remove(self, path):
        idx = self._hash(path)
        self.buckets[idx] = [p for p in self.buckets[idx] if p[0] != path]
        self.paths.pop(path, None)

    def get(self, path):
        return self.paths.get(path)


class LinkGraph:
    def __init__(self):
        self.adj = {}

    def add_node(self, path):
        if path not in self.adj:
            self.adj[path] = []

    def add_link(self, src, dst):
        self.add_node(src)
        self.add_node(dst)
        if dst not in self.adj[src]:
            self.adj[src].append(dst)

    def remove_node(self, path):
        self.adj.pop(path, None)
        for k in list(self.adj):
            self.adj[k] = [x for x in self.adj[k] if x != path]

    def bfs(self, start):
        if start not in self.adj:
            return []
        visited = {start}
        order = []
        q = deque([start])
        while q:
            cur = q.popleft()
            order.append(cur)
            for nxt in self.adj[cur]:
                if nxt not in visited:
                    visited.add(nxt)
                    q.append(nxt)
        return order

    def dfs(self, start):
        if start not in self.adj:
            return []
        visited = set()
        order = []

        def _visit(u):
            visited.add(u)
            order.append(u)
            for nxt in self.adj[u]:
                if nxt not in visited:
                    _visit(nxt)

        _visit(start)
        return order


# ============================================================
# 05 & 06 · SEARCH & SORTING (Linear, Binary, Merge & Quick)
# ============================================================
def linear_search(files, name):
    for i, f in enumerate(files):
        if f.name == name:
            return i, f
    return -1, None


def binary_search(sorted_files, name):
    lo, hi = 0, len(sorted_files) - 1
    while lo <= hi:
        mid = (lo + hi) // 2
        if sorted_files[mid].name == name:
            return mid, sorted_files[mid]
        if sorted_files[mid].name < name:
            lo = mid + 1
        else:
            hi = mid - 1
    return -1, None


def merge_sort(items, key_fn):
    if len(items) <= 1:
        return items[:]
    mid = len(items) // 2
    left = merge_sort(items[:mid], key_fn)
    right = merge_sort(items[mid:], key_fn)
    out = []
    i = j = 0
    while i < len(left) and j < len(right):
        if key_fn(left[i]) <= key_fn(right[j]):
            out.append(left[i])
            i += 1
        else:
            out.append(right[j])
            j += 1
    return out + left[i:] + right[j:]


def quick_sort(items, key_fn):
    if len(items) <= 1:
        return items[:]
    pivot = key_fn(items[len(items) // 2])
    left = [x for x in items if key_fn(x) < pivot]
    mid = [x for x in items if key_fn(x) == pivot]
    right = [x for x in items if key_fn(x) > pivot]
    return quick_sort(left, key_fn) + mid + quick_sort(right, key_fn)


# ============================================================
# SYSTEM ENGINE: Combines All Structures Together
# ============================================================
class MiniFileSystem:
    def __init__(self):
        self.root = FSNode("root", is_folder=True)
        self.path_dict = PathDictionary()
        self.undo_stack = UndoStack()
        self.task_queue = TaskQueue()
        self.history_list = OperationLinkedList()
        self.min_heap = MinHeapStorage()
        self.link_graph = LinkGraph()
        self._register(self.root)

    def _register(self, node):
        p = node.get_path()
        self.path_dict.put(p, node)
        self.link_graph.add_node(p)
        if node.is_folder:
            for child in node.children.values():
                self._register(child)

    def _unregister(self, node):
        p = node.get_path()
        self.path_dict.remove(p)
        self.link_graph.remove_node(p)
        if node.is_folder:
            for child in list(node.children.values()):
                self._unregister(child)

    def _norm(self, path):
        p = (path or "/").strip()
        return "/" if p in ("", "/") else "/" + p.lstrip("/")

    def create_folder(self, name, parent_path="/", record=True):
        parent = self.path_dict.get(self._norm(parent_path))
        if not parent or not parent.is_folder:
            raise ValueError("Parent folder not found")
        if name in parent.children:
            raise ValueError("Folder already exists")
        folder = FSNode(name, is_folder=True, parent=parent)
        parent.children[name] = folder
        self._register(folder)
        self.history_list.append(f"CREATE DIR {folder.get_path()}")
        if record:
            self.undo_stack.push(("create", folder.get_path()))

    def create_file(self, name, size=0, folder_path="/", record=True):
        folder = self.path_dict.get(self._norm(folder_path))
        if not folder or not folder.is_folder:
            raise ValueError("Folder not found")
        if name in folder.children:
            raise ValueError("File already exists")
        f = FSNode(name, is_folder=False, size=size, parent=folder)
        folder.children[name] = f
        self._register(f)
        self.history_list.append(f"CREATE FILE {f.get_path()} ({size}B)")
        if record:
            self.undo_stack.push(("create", f.get_path()))

    def delete_node(self, target_path, record=True):
        p = self._norm(target_path)
        if p == "/":
            raise ValueError("Cannot delete root")
        node = self.path_dict.get(p)
        if not node:
            raise ValueError("Path not found")
        parent = node.parent
        del parent.children[node.name]
        self._unregister(node)
        self.history_list.append(f"DELETE {p}")
        if record:
            self.undo_stack.push(("delete", node, parent.get_path()))

    def undo(self):
        action = self.undo_stack.pop()
        if not action:
            return "Nothing to undo."
        if action[0] == "create" and self.path_dict.get(action[1]):
            self.delete_node(action[1], record=False)
            self.history_list.append(f"UNDO CREATE {action[1]}")
            return f"Undid {action[1]}"
        if action[0] == "delete":
            _, node, parent_path = action
            parent = self.path_dict.get(parent_path)
            if parent and parent.is_folder:
                node.parent = parent
                parent.children[node.name] = node
                self._register(node)
                self.history_list.append(f"UNDO DELETE {node.get_path()}")
                return f"Restored {node.get_path()}"
        return "Undo failed."

    # Preorder recursive display
    def preorder_display(self, node=None, level=0):
        cur = node or self.root
        tag = "[DIR]" if cur.is_folder else f"[FILE {cur.size}B]"
        lines = [f"{'  ' * level}{tag} {cur.name} ({cur.get_path()})"]
        if cur.is_folder:
            for name in sorted(cur.children):
                lines.extend(self.preorder_display(cur.children[name], level + 1))
        return "\n".join(lines) if level == 0 else lines

    # Recursive subtree size
    def subtree_size(self, node=None):
        cur = node or self.root
        if not cur.is_folder:
            return cur.size
        return sum(self.subtree_size(child) for child in cur.children.values())

    def collect_files(self, node=None):
        cur = node or self.root
        if not cur.is_folder:
            return [cur]
        out = []
        for child in cur.children.values():
            out.extend(self.collect_files(child))
        return out

    def sort_files(self, by="name"):
        files = self.collect_files()
        if by == "size":
            return quick_sort(files, lambda f: f.size)
        return merge_sort(files, lambda f: f.name.lower())

    # 07 · MEMORY MODEL & 08 · BIG-O ANALYSIS
    def memory_and_efficiency(self):
        files = self.collect_files()

        t0 = time.perf_counter()
        linear_search(files, "missing")
        t_lin = (time.perf_counter() - t0) * 1000

        sorted_files = merge_sort(files, lambda f: f.name.lower())
        t0 = time.perf_counter()
        binary_search(sorted_files, "missing")
        t_bin = (time.perf_counter() - t0) * 1000

        t0 = time.perf_counter()
        merge_sort(files, lambda f: f.name.lower())
        t_merge = (time.perf_counter() - t0) * 1000

        t0 = time.perf_counter()
        quick_sort(files, lambda f: f.size)
        t_quick = (time.perf_counter() - t0) * 1000

        static_array = [0] * 4
        dynamic_list = []
        for i in range(4):
            static_array[i] = i
            dynamic_list.append(i)
        dynamic_list.append(4)

        return (
            f"Subtree Total Size: {self.subtree_size()} B | Files: {len(files)}\n"
            f"Dictionary Lookup: O(1) avg | Linear: O(n) {t_lin:.4f} ms | Binary: O(log n) {t_bin:.4f} ms\n"
            f"Merge Sort: O(n log n) {t_merge:.4f} ms | Quick Sort: avg O(n log n) {t_quick:.4f} ms\n"
            f"Tree Preorder: O(n) | Link Graph BFS/DFS: O(V+E) | Stack/Queue: O(1) | Min-Heap: O(log n)\n"
            f"Static Array (fixed size, O(1) index): {static_array} vs Dynamic List (grows at runtime): {dynamic_list}\n"
            f"Operation History (Linked List): {self.history_list.to_list()}"
        )


# ============================================================
# 08 · IMPLEMENTATION: Dark Mode Tkinter GUI
# ============================================================
class StepDialog(tk.Toplevel):
    def __init__(self, parent, title, steps, on_finish, bg="#121212", fg="#e6e6e6", entry_bg="#1e1e1e", btn_bg="#2a2a2a"):
        super().__init__(parent)
        self.title(title)
        self.geometry("360x185")
        self.configure(bg=bg)
        self.steps = steps
        self.on_finish = on_finish
        self.index = 0
        self.values = []

        self.lbl_step = tk.Label(self, bg=bg, fg="#e06c3a", font=("Segoe UI", 10, "bold"))
        self.lbl_step.pack(anchor="w", padx=16, pady=(14, 2))

        self.lbl_prompt = tk.Label(self, bg=bg, fg=fg, font=("Segoe UI", 10))
        self.lbl_prompt.pack(anchor="w", padx=16, pady=(0, 6))

        self.entry = tk.Entry(self, bg=entry_bg, fg=fg, insertbackground=fg, relief="flat", font=("Segoe UI", 10))
        self.entry.pack(fill="x", padx=16, ipady=4)
        self.entry.bind("<Return>", lambda _e: self.next_step())

        self.btn = tk.Button(
            self, text="Next", command=self.next_step,
            bg=btn_bg, fg=fg, activebackground="#383838", activeforeground="#ffffff", relief="flat", padx=14, pady=4
        )
        self.btn.pack(anchor="e", padx=16, pady=14)
        self.load_step()

    def load_step(self):
        prompt, default = self.steps[self.index]
        self.lbl_step.config(text=f"Step {self.index + 1} of {len(self.steps)}")
        self.lbl_prompt.config(text=prompt)
        self.entry.delete(0, "end")
        self.entry.insert(0, default)
        self.entry.focus()
        self.btn.config(text="Finish" if self.index == len(self.steps) - 1 else "Next")

    def next_step(self):
        val = self.entry.get().strip()
        if not val:
            messagebox.showwarning("Input Required", "Please enter a value.", parent=self)
            return
        self.values.append(val)
        if self.index == len(self.steps) - 1:
            self.destroy()
            self.on_finish(self.values)
            return
        self.index += 1
        self.load_step()


class SimulatorGUI(tk.Tk):
    BG = "#121212"
    PANEL = "#1b1b1b"
    BTN = "#262626"
    BTN_ACTIVE = "#363636"
    FG = "#e6e6e6"

    def __init__(self):
        super().__init__()
        self.title("Mini File System Simulator")
        self.geometry("800x510")
        self.configure(bg=self.BG)
        self.fs = MiniFileSystem()
        self._seed_slides_example()
        self._build_ui()
        self.refresh_view()

    def _seed_slides_example(self):
        self.fs.create_folder("Documents", "/")
        self.fs.create_folder("Projects", "/")
        self.fs.create_file("report.py", 420, "/Documents")
        self.fs.create_file("notes.txt", 180, "/Documents")
        self.fs.create_file("app.py", 950, "/Projects")
        self.fs.link_graph.add_link("/Documents", "/Documents/report.py")
        self.fs.link_graph.add_link("/Projects/app.py", "/Documents/notes.txt")

    def _btn(self, parent, text, cmd):
        return tk.Button(
            parent, text=text, command=cmd,
            bg=self.BTN, fg=self.FG, activebackground=self.BTN_ACTIVE, activeforeground="#ffffff",
            relief="flat", padx=8, pady=4, font=("Segoe UI", 9)
        )

    def _build_ui(self):
        bar = tk.Frame(self, bg=self.PANEL, padx=6, pady=6)
        bar.pack(fill="x")

        buttons = [
            ("New Folder", self.new_folder),
            ("New File", self.new_file),
            ("Delete", self.delete_item),
            ("Undo (LIFO)", self.do_undo),
            ("Search", self.do_search),
            ("Sort Name (Merge)", lambda: self.do_sort("name")),
            ("Sort Size (Quick)", lambda: self.do_sort("size")),
            ("Queue/Heap/Graph", self.do_structures),
            ("Memory & Big-O", self.do_analysis),
        ]
        for label, fn in buttons:
            self._btn(bar, label, fn).pack(side="left", padx=2)

        self.view = tk.Text(
            self, bg=self.PANEL, fg=self.FG, insertbackground=self.FG,
            relief="flat", padx=12, pady=12, font=("Consolas", 10)
        )
        self.view.pack(fill="both", expand=True, padx=8, pady=8)

    def refresh_view(self, extra=None):
        self.view.delete("1.0", "end")
        self.view.insert("end", self.fs.preorder_display() + "\n")
        if extra:
            self.view.insert("end", "\n" + extra + "\n")

    def new_folder(self):
        StepDialog(
            self, "New Folder",
            [("Parent folder path:", "/"), ("Folder name:", "")],
            self._create_folder,
            bg=self.BG, fg=self.FG, entry_bg=self.BTN, btn_bg=self.BTN_ACTIVE
        )

    def _create_folder(self, vals):
        try:
            self.fs.create_folder(vals[1], vals[0])
            self.refresh_view()
        except Exception as e:
            messagebox.showerror("Error", str(e), parent=self)

    def new_file(self):
        StepDialog(
            self, "New File",
            [("Target folder path:", "/"), ("File name:", ""), ("File size (bytes):", "100")],
            self._create_file,
            bg=self.BG, fg=self.FG, entry_bg=self.BTN, btn_bg=self.BTN_ACTIVE
        )

    def _create_file(self, vals):
        try:
            sz = int(vals[2])
            if sz < 0:
                raise ValueError("Size must be >= 0")
            self.fs.create_file(vals[1], sz, vals[0])
            self.refresh_view()
        except Exception as e:
            messagebox.showerror("Error", str(e), parent=self)

    def delete_item(self):
        StepDialog(
            self, "Delete Path",
            [("Path to delete:", "")],
            self._delete_path,
            bg=self.BG, fg=self.FG, entry_bg=self.BTN, btn_bg=self.BTN_ACTIVE
        )

    def _delete_path(self, vals):
        try:
            self.fs.delete_node(vals[0])
            self.refresh_view()
        except Exception as e:
            messagebox.showerror("Error", str(e), parent=self)

    def do_undo(self):
        self.refresh_view(self.fs.undo())

    def do_search(self):
        query = simpledialog.askstring("Search", "Enter file name or full path:", parent=self)
        if not query:
            return
        q = query.strip()
        files = self.fs.collect_files()
        idx_l, f_l = linear_search(files, q)
        sorted_f = merge_sort(files, lambda f: f.name.lower())
        idx_b, f_b = binary_search(sorted_f, q)
        d_node = self.fs.path_dict.get("/" + q.lstrip("/"))
        msg = (
            f"Path Dictionary O(1): {d_node.get_path() if d_node else 'Not found'}\n"
            f"Linear Search O(n): index={idx_l}, found={f_l.get_path() if f_l else None}\n"
            f"Binary Search O(log n): index={idx_b}, found={f_b.get_path() if f_b else None}"
        )
        self.refresh_view(msg)

    def do_sort(self, by):
        res = self.fs.sort_files(by)
        algo = "Merge Sort" if by == "name" else "Quick Sort"
        lines = [f"Sorted by {by} ({algo}):"] + [f"  {f.name} ({f.size}B) -> {f.get_path()}" for f in res]
        self.refresh_view("\n".join(lines))

    def do_structures(self):
        self.fs.task_queue.enqueue("OPEN")
        self.fs.task_queue.enqueue("SEARCH")
        self.fs.task_queue.enqueue("SORT")
        oldest_task = self.fs.task_queue.dequeue()

        self.fs.min_heap.push(1, "UrgentScan")
        self.fs.min_heap.push(4, "RoutineCheck")
        urgent = self.fs.min_heap.pop()
        smallest = [(f.name, f.size) for f in MinHeapStorage.smallest_files(self.fs.collect_files(), 2)]

        start = simpledialog.askstring("Link Graph", "Start path:", initialvalue="/Documents", parent=self) or "/Documents"
        msg = (
            f"Queue FIFO (oldest first): {oldest_task}\n"
            f"Min-Heap (urgent task): {urgent} | Smallest files: {smallest}\n"
            f"Link Graph BFS: {self.fs.link_graph.bfs(start)}\n"
            f"Link Graph DFS: {self.fs.link_graph.dfs(start)}"
        )
        self.refresh_view(msg)

    def do_analysis(self):
        self.refresh_view(self.fs.memory_and_efficiency())


if __name__ == "__main__":
    SimulatorGUI().mainloop()